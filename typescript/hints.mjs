// What to change when the translator refuses code. `fail` adds the first hint whose
// pattern matches its reason, so a fail site needs no hint of its own. A hint names the
// smallest rewrite the translator accepts, or says there is none yet.
import ts from "typescript";

export const PREFIX = "How to fix: ";
const NONE = "there is no rewrite the translator accepts yet; keep this code out of the functions a guarantee reaches";
const none = why => `${NONE} (${why})`;

const TYPES = "use `number`, `bigint`, `boolean`, `string`, `T | null`, `T | undefined`, an interface, a string-literal union, a union tagged by `kind`, an array, `Map` or `Set`";
const REGEX = "use a regular expression literal (or a `const` set to one) with `test`, `replace`, `replaceAll`, `split` or `match(re) !== null`, built from code units, classes, `.`, `^`, `$`, `*`, `+`, `?`, `|` and groups with the flags `i` and `g` at most; or string methods (`startsWith`, `includes`, `indexOf`, a loop over `charCodeAt`)";
const COPY = "change a copy (`const next = [...xs]` or `{ ...obj }`) and return it";
const TAGGED = "declare the union as a named `type` whose members each have a string literal field named `kind` (`type Shape = { kind: \"circle\"; r: number } | { kind: \"square\"; side: number }`), and read members inside `switch (x.kind)`";
const FUNCTION = "call a module-level function by name inside an inline callback (`xs.map(x => g(x))`); function values and function types have no translation yet";
const NULL_FIRST = "test the value for `null` on its own, first (`if (x !== null && ...)`), or return early (`if (x === null) return ...`)";
const PACKAGE = "list the call under `assumes` in proofci.yaml (a named import from a package, a function of its inputs; see docs/typescript.md#outside-calls), or under `effects` if it is awaited";

// Calls the translator can't see: built-ins with no model, package imports, calls through values.
function callHint({ node, checker }) {
  if (!node || !ts.isCallExpression(node)) return undefined;
  const callee = node.expression;
  const text = callee.getText();
  if (ts.isPropertyAccessExpression(callee)) {
    const receiver = callee.expression;
    const type = checker.getTypeAtLocation(receiver);
    if (ts.isRegularExpressionLiteral(receiver) || type.symbol?.name === "RegExp") return REGEX;
    if (/^(Object|Reflect)\./.test(text)) return "declare the object as `Record<string, V>` to use `Object.keys` or `Object.values` on it, or read the fields by name; an interface can have keys its type doesn't list, so other reflection isn't translated";
    if (/^JSON\./.test(text)) return none("`JSON` has no model; parse at the boundary and pass typed values in");
    if (/^Array\.(from|of)$/.test(text)) return "build the array with a literal, spread (`[...set]`) or a loop";
    if (/^Array\.isArray$/.test(text)) return "drop the test: the declared type already says whether it is an array";
    if (/^Date\.|^performance\./.test(text)) return none("the clock is not a function of the inputs; pass the time in as a `number` parameter");
    if (/^(crypto|Math\.random)/.test(text)) return none("randomness is not a function of the inputs");
    if (/^console\./.test(text)) return "remove the logging from the function a guarantee reaches";
  }
  if (ts.isIdentifier(callee)) {
    if (/^(parseInt|parseFloat|Number|String|Boolean|BigInt|isNaN|isFinite|encodeURIComponent|decodeURIComponent|structuredClone|setTimeout|setInterval|fetch)$/.test(callee.text)) {
      if (callee.text === "String") return "use a template (`${n}`) or `n.toString()`";
      if (callee.text === "Boolean") return "compare explicitly (`x !== null`, `s.length > 0`)";
      if (callee.text === "Number") return "test for `null` or `undefined` first, so `Number` gets a plain `string`, `boolean` or `number`";
      return none(`\`${callee.text}\` has no model yet`);
    }
    const site = checker.getSymbolAtLocation(callee)?.declarations?.[0];
    if (site && ts.isImportSpecifier(site) && !site.parent.parent.parent.moduleSpecifier.text.startsWith(".")) {
      const module = site.parent.parent.parent.moduleSpecifier.text;
      const signature = checker.getResolvedSignature(node);
      const shown = signature ? `, \`signature: "${checker.signatureToString(signature)}"\`` : "";
      return `list it under \`assumes\` in proofci.yaml as \`call: ${module}::${(site.propertyName ?? site.name).text}\`${shown} (only for a function whose result depends on nothing but its arguments)`;
    }
    if (site && (ts.isParameter(site) || ts.isVariableDeclaration(site) || ts.isPropertySignature(site))) return FUNCTION;
  }
  if (ts.isPropertyAccessExpression(callee)) return "call a module-level function of the package by name; methods of objects and classes can't be called yet";
  return undefined;
}

// A named type: tell enums, classes and library types apart.
function namedTypeHint({ message, node, checker, program }) {
  const named = /the type `([A-Za-z_$][\w$.]*)[`<]/.exec(message)?.[1];
  if (!named || !node) return undefined;
  const [first, ...rest] = named.split(".");
  let symbol = checker.resolveName(first, node, rest.length ? ts.SymbolFlags.Namespace | ts.SymbolFlags.Alias : ts.SymbolFlags.Type | ts.SymbolFlags.Alias, false);
  if (symbol && symbol.flags & ts.SymbolFlags.Alias) symbol = checker.getAliasedSymbol(symbol);
  if (!symbol) return undefined;
  const declaration = symbol.declarations?.[0];
  if (symbol.flags & ts.SymbolFlags.Enum) return `replace the \`enum\` with a string-literal union (\`type ${named} = "a" | "b"\`) and compare with the strings`;
  if (named === "Date") return none("`Date` has no model; pass a timestamp as a `number` of milliseconds");
  if (named === "RegExp") return REGEX;
  if (named === "Promise") return "await it inside an `async` function; a promise can't be stored or passed";
  if (declaration && (program.isSourceFileDefaultLibrary(declaration.getSourceFile()) || declaration.getSourceFile().isDeclarationFile)) {
    return `pass the plain values the function needs (strings, numbers, an interface) instead of the library object \`${named}\`; library and DOM types are opaque outside \`async\` code`;
  }
  if (symbol.flags & ts.SymbolFlags.Class) return `pass the fields the function needs in an interface instead of an instance of the class \`${named}\`; classes have no translation yet outside \`async\` code`;
  return undefined;
}

function emptyRecordHint({ node, checker }) {
  const type = node && checker.getTypeAtLocation(node);
  if (type && checker.getNonNullableType(type).getCallSignatures().length) return FUNCTION;
  return "give the type at least one field, or drop the value: a type with no fields (`{}`) carries nothing a proof could use";
}

const METHODS = {
  pow: "write the product out with one factor per power (`a * a * a` for `Math.pow(a, 3)`)",
  random: none("randomness is not a function of the inputs"),
  sort: none("`sort` has no model; keep the input sorted, or prove the guarantee for the unsorted list"),
  reverse: "build the reversed array with a loop from the end, pushing onto a new local array",
  pop: "read the last element with `xs[xs.length - 1]`",
  shift: "read the first element with `xs[0]` and continue from `xs.slice(1)`",
  push: "push onto a local array the function created (`const out: T[] = []`), then store it",
  splice: "build the new array with `slice` and spread (`[...xs.slice(0, i), ...xs.slice(i + 1)]`)",
  forEach: "use a `for...of` loop",
  entries: "loop over the array with a `for` loop over the indices",
  keys: "loop over an array of the keys kept alongside the `Map`",
  values: "loop over an array of the values kept alongside the `Map`",
  match: REGEX,
  matchAll: REGEX,
  search: REGEX,
  test: REGEX,
  localeCompare: "compare with `<` and `===`, which compare UTF-16 code units",
  toFixed: "work in whole units (cents, not dollars) so no rounding is needed",
};
function calledMethod(node) {
  if (node && ts.isPropertyAccessExpression(node.parent) && ts.isCallExpression(node.parent.parent)) node = node.parent.parent;
  const callee = node && ts.isCallExpression(node) ? node.expression : undefined;
  return callee && ts.isPropertyAccessExpression(callee) ? METHODS[callee.name.text] : undefined;
}
const method = text => /`(?:\.|Math\.|Number\.)?(\w+)(?:\(\.\.\.\))?`/.exec(text)?.[1];

const KINDS = {
  RegularExpressionLiteral: REGEX,
  TypeOfExpression: "drop the `typeof` test: the declared type already says what the value is; values whose type is `any`, `unknown` or a union of primitives have no translation yet",
  NewExpression: "build a plain object literal of an interface type; only `new Map()`, `new Set(array)` and `new Error(message)` can be created",
  ForInStatement: "loop over an array or a `Set` with `for...of`",
  DoStatement: "write `while (true) { ...; if (!(condition)) break; }`",
  LabeledStatement: "move the inner loop into a function that returns, instead of `break label`",
  ArrowFunction: FUNCTION,
  FunctionExpression: FUNCTION,
  FunctionDeclaration: "move the nested function to module level and pass it what it reads",
  ClassDeclaration: none("classes have no translation yet"),
  ThisKeyword: none("`this` has no translation yet; pass the object as a parameter of a module-level function"),
  DeleteExpression: "build a new object with only the fields to keep",
  SpreadElement: "pass the arguments one by one",
  VoidExpression: "remove `void`",
  TaggedTemplateExpression: none("tagged templates call a function the translator can't see"),
  ConditionalType: TYPES,
};

// [pattern on the reason, hint or a function of { message, node, checker, program }], first match wins.
export const HINTS = [
  // files and setup
  [/turns off compiler errors/, "remove the `@ts-ignore`, `@ts-expect-error` or `@ts-nocheck` comment and fix the error it hides"],
  [/an import that exists only for its side effects/, "remove the import, or move the function a guarantee reaches into a file without one"],
  [/replaces a built-in/, "move the function into a file that doesn't change built-ins (no `prototype`, `globalThis` or `Object.defineProperty` on a built-in)"],
  [/sits beside the TypeScript source/, "delete the compiled file next to the `.ts` file"],
  [/is outside the translated package/, `use types and functions of the package itself; for a call into another package, ${PACKAGE}`],
  [/^\S+ does not exist$/, "fix the path of the target's `function` in proofci.yaml"],
  [/is not a top-level function in/, "name a module-level `function` or `const f = (...) => ...` in proofci.yaml; methods and nested functions can't be targets yet"],
  [/TypeScript error: Element implicitly has an 'any' type because expression/, "keep the data in a `Map` and use `m.get(k)`; an object can't be indexed by a computed key"],
  [/TypeScript error: .*implicitly has an? '?any'? type|TypeScript error: Parameter has a name but no type/, "write the type out; the check reads code with `strict` on"],
  [/TypeScript error: .*(lacks ending return|Not all code paths return)/, "end every path with `return` or `throw`"],
  [/TypeScript error: .*is of type 'unknown'/, "give the value a declared type (a caught error can only have `message` and `name` read)"],
  [/TypeScript error: Cannot find (name|module|namespace)/, "add the package that declares it to the lockfile (ProofCI installs from it), or import the name"],
  [/TypeScript error: /, "fix the compiler error; the check reads code with `strict` on, so errors the project's own settings allow still count"],
  [/has no Lean spelling yet/, "rename it with ASCII letters, digits and `_`"],
  [/a variable can't be called/, "rename the variable"],

  // types
  [/only numbers, strings, booleans and string-literal unions can be keys/, "key the `Map` or `Set` by a `number`, `string`, `boolean`, `bigint` or string-literal union, for example an object's `id`"],
  [/the type `(any|unknown)(\[\])?`/, "write the type the value really has; `any` and `unknown` can only be narrowed by an `effects` entry's `narrowed` signature for awaited calls"],
  [/the type `Record</, "use `Record<string, V>` (string keys), or an interface with named fields"],
  [/record of dynamic keys whose values may be `null`/, "leave missing entries out of the record instead of storing `undefined` (`k in r` tells them apart)"],
  [/the type allows both `null` and `undefined`/, "return or pass a value whose type has one nullish value (`T | null` or `T | undefined`); a caller can tell `null` from `undefined`, but the model holds both as one `none`"],
  [/`null` argument where the parameter has a default/, "omit the argument or pass `undefined` for the default; pass `null` only to a parameter without a default"],
  [/a defaulted parameter whose type is only `undefined`/, "give the default a value type (`x: number = 0`), or make the parameter optional without a default (`x?: number`)"],
  [/`typeof x === \"undefined\"` is only supported on a parameter or local variable/, "test a parameter or local variable directly, or use `x === undefined` where its type includes `undefined`"],
  [/`typeof x === \"undefined\"` is only supported where `x`'s type includes `undefined`/, "remove the test (it is always false for this type), or declare the value with `T | undefined`"],
  [/`typeof x === \"undefined\"` does not narrow a value already typed `undefined`/, "remove the test; the value is already known to be `undefined`"],
  [/`typeof x === \"undefined\"` can't tell `null` from `undefined`/, "use a type with one nullish value (`T | null` or `T | undefined`), or use a loose `== null` test when both missing meanings are intentional"],
  [/this optional chain can't be null here/, "remove the nullish test; the chain's type says it can't produce that value"],
  [/where the type's nullish value is/, "use the nullish value the type declares (`null` for `T | null`, `undefined` for `T | undefined`)"],
  [/where the type doesn't allow it/, "use the nullish value the type declares, or widen the type to allow the value being written"],
  [/a value that may be `null` or `undefined` can't be used where only one nullish value is allowed/, "narrow or split the value before the call so each use has one nullish meaning"],
  [/an argument that may be `undefined` can't be represented against this defaulted parameter/, "narrow the argument before the call, or change the defaulted parameter's type to match the argument"],
  [/exactly one side of a null check must be the nullish literal/, "write the check as `x === null`, `x !== undefined`, `x == null` or the matching negation"],
  [/record of dynamic keys that holds itself/, "give the nested level named fields, or use a `Map<string, V>`"],
  [/records with number or symbol keys/, "key the record by strings (`Record<string, V>`, `String(n)` as the key), or use a `Map<number, V>`"],
  [/a record of dynamic keys is only read and written with string keys/, "convert the key to a string first (`r[String(k)]`)"],
  [/`\?\.\[\]` on a record of dynamic keys/, "check the record first (`r === undefined ? d : r[k]`)"],
  [/a record of dynamic keys is only built empty/, "start from `{}` or `{ ...r }` and set the keys one by one (`out[k] = v`)"],
  [/`Object\.entries` is not supported yet/, "loop over `Object.keys(r)` and read `r[k]`"],
  [/`Object\.\w+` is only supported on records of dynamic keys/, "declare the value as `Record<string, V>`, or read its fields by name"],
  [/`in` is only supported on records of dynamic keys/, "compare the field with `undefined`, or declare the value as `Record<string, V>`"],
  [/the type `(Partial|Required|Readonly|Pick|Omit|NonNullable|ReturnType|Parameters|Awaited|Exclude|Extract)</, "write the fields out as an interface (`?:` for optional ones) instead of the utility type"],
  [/the type `\w+\.(infer|input|output)</, "write the type out as an interface and use it instead of the type inferred from the schema"],
  [/the type `(object|\{\})`/, "write an interface with the fields the code reads"],
  [/the type `\[/, "use fixed-length tuples (`readonly [A, B]`) with static reads and destructuring, or use an interface with named fields; optional, rest and variadic tuple elements stay refused"],
  [/the type `[^`]*=>/, FUNCTION],
  [/the type `[^`]*\|/, TAGGED],
  [/the type `/, ctx => namedTypeHint(ctx) ?? TYPES],
  [/^this type is not supported yet|the type of this variable is not supported yet|this object literal is not supported yet/, TYPES],
  [/empty records are not supported/, emptyRecordHint],
  [/an inline object type over a type parameter/, "declare the object type as a generic `interface` (`interface Box<T> { value: T }`) and use it (`Box<T>`)"],
  [/`Array\.isArray` is only supported on values typed as arrays/, "give the value a type that is an array or `null`/`undefined` (`string[] | undefined`)"],
  [/would be wrapped twice here/, "write `T extends {}` on the function's type parameter, or use the generic type at an argument that can't be `null` or `undefined` (`Slot<number>`)"],
  [/could itself be `null` or `undefined`/, "write `T extends {}` on the type parameter, so `T | undefined` adds exactly one value"],
  [/a generic type over a type parameter with a bound|a generic type over a type parameter is not supported yet when its own parameters have a bound/, "drop the bound (`T extends ...`) where the generic type or the function is declared, or use the generic type at a concrete type (`Page<string>`)"],
  [/a generic type that contains itself at a growing type argument/, "use the same type arguments where the type contains itself (`next: Node<T> | null`)"],
  [/this generic type is not supported yet|a generic union over a type parameter has no description yet/, "write the union without type parameters, as one named `type` per type argument the code uses"],
  [/type parameter `[^`]*` can't be read off this call/, "make the type parameter appear in a parameter or the result type, or drop it"],
  [/is called at `.*` where it takes `.*`, which is not supported yet/, "pass arguments whose types match the declared parameter types, or call a function that isn't generic"],
  [/this use of a generic type has no arguments to read/, "write the type arguments out where the generic type is used (`Page<string>`)"],
  [/a generic type over a type parameter/, "use the generic type at a concrete type (`Page<string>`), not at the function's own type parameter"],
  [/recursive types are not supported yet|holds a value of the type it sits in/, "in `async` code a recursive type is cut to an opaque handle, also in the functions it calls: pass the parts the function needs as parameters"],
  [/a generic type that holds itself/, "use it at concrete type arguments (`Tree<number>`), not at a type parameter"],
  [/a type that recurs through an inline object type/, "declare the inline object as a named `interface`, so the types that hold each other are all declared (`interface Node { kids: Edge[] } interface Edge { to: Node }`)"],
  [/a recursive type that holds itself inside/, "hold the type itself in an array, `T | null` or an optional field (`children: Tree[]`), not in a `Map`, `Set` or tuple"],
  [/a recursive type with no finite value/, "make the field that holds the type nullable, optional or an array (`next: T | null`), so a value can end"],
  [/`lastIndexOf` with a start index/, "search the front of the array (`xs.slice(0, i + 1).lastIndexOf(v)` for `i >= 0`)"],
  [/`at` takes one index/, "pass one index (`xs.at(-1)`)"],
  [/`at` on an array that may hold/, "index from the end explicitly (`xs[xs.length - 1]`)"],
  [/only `flat\(\)` without a depth/, "call `flat()` once per level (`xs.flat().flat()`)"],
  [/`flat` is only supported on an array of arrays/, "spread each inner collection into an array first (`xs.map(s => [...s]).flat()`)"],
  [/`flatMap` is only supported with a callback that returns an array/, "return an array from the callback (`x => [f(x)]`), or use `map`"],
  [/would share a Lean name/, "rename one of the two declarations"],
  [/is not a plain field/, "declare it as a field (`name: T`), not a method, getter or computed key"],
  [/unions must be tagged records|union members need a string/, TAGGED],
  [/is not a safe integer/, "work in whole units (cents, basis points); `number` is a safe integer here, so only arithmetic that could leave the integers (`/`, `Math.round`, a `Number.is*` test, `NaN`/`Infinity`) gets the full double model"],
  [/`toFixed` on a double|a double can't be printed yet|`toString` on a double/, "format the value in the host and pass it back as a `string`, or compare against an exact `number`"],
  [/only parses to an integer for now/, "parse at the boundary and pass the `number` in"],
  [/isn't bridged yet — write the loop/, "write the loop by hand, or keep the index an integer (a `for` loop, `xs.findIndex` on integers)"],
  [/declare it with the same numbers/, "a `const` keeps the numeric mode it was declared for: integer literals read as doubles only inside double code, and a fractional `const` can't be read by integer code"],
  [/is taken — rename it or the constant/, "a constant re-evaluated for double code is named `<const>Dbl` — rename whichever `Dbl`-suffixed name it collides with"],
  [/is used from both safe-integer and double code/, "a helper can't serve both numeric modes — copy it under a second name so each caller gets the one in its mode"],
  [/real `number` arithmetic inside `async` isn't bridged yet/, "keep the awaited calls in the `async` function and move the arithmetic into a plain function it calls"],

  // functions
  [/this function has no body to translate/, `translate a function with a body (not an overload or \`declare\`); for a package function, ${PACKAGE}`],
  [/is a remeda `lazy`\/`purryOn`-style dispatch helper/, "dispatch with `purryN` or `purryWithLazyN` instead — other lazy `pipe` fusion helpers have no model, and the plain dispatcher's calls behave the same"],
  [/is overloaded and this call resolves to its implementation signature/, "call one of the declared overloads; the implementation signature isn't callable"],
  [/whose types aren't its implementation's, so the model doesn't cover it/, "call it with the types its implementation takes (for remeda's `add`, `number` rather than `bigint`), or give the other types an implementation of their own"],
  [/(call doesn't name an implementation function the translator can see|takes exactly|is only modelled when its (second|third) argument is `arguments\.length`|is only modelled when its `lazy` argument is a name|passes .* argument\(s\); the dispatch needs exactly|can only dispatch on the dispatcher's own parameters)/, "keep the dispatcher a single `return purry(impl, args)`, `return purryN(impl, arguments.length, …)` or `return purryWithLazyN(impl, lazyImpl, arguments.length, …)` over the dispatcher's own parameters"],
  [/declared signatures don't pick|declares no data-first overload|data-last overload doesn't return/, "declare one data-first overload (`f(data, arg): R`) and at most one data-last overload (`f(arg): (data) => R`)"],
  [/must write out their types/, "write them into the function's signature"],
  [/async generators|generators are not supported/, "return an array instead of using `yield`"],
  [/must have a return type of the form `Promise<T>`/, "write the return type as `Promise<T>`"],
  [/can't be read as if nothing else ran between its `await`s/, "read what the code needs into local `const`s before the first `await`, or pass it as an argument; see docs/typescript.md#async-code"],
  [/returns nothing, so it can only be called for its effects/, "call it as its own statement"],
  [/rest parameters/, "take an array parameter (`xs: number[]`) instead of `...xs`"],
  [/this parameter shape/, "take a plain parameter and destructure it in the body"],
  [/only plain destructuring/, "destructure without defaults, nesting or `...rest` (`const { a, b } = x`), or read the fields (`x.a ?? 0`)"],
  [/array destructuring/, "read the elements by index (`const first = xs[0]`)"],
  [/reaches the end of the function without `return`/, "end every path with `return` or `throw`"],
  [/`return` without a value/, "return a value on every path"],
  [/`return` here is not supported yet/, "set a variable and `break`, then return after the loop"],
  [/labels are not supported/, KINDS.LabeledStatement],
  [/this `break` or `continue` is not supported yet/, "use a flag variable in the loop condition"],
  [/a nested block that returns/, "remove the braces of the bare `{ }` block"],

  // in-place changes and assignment
  [/reading a module-level `let` or `var`/, "declare it `const`, or pass the value as a parameter"],
  [/may be shared with the caller/, COPY],
  [/is an element of an array that is changed in place/, "copy the element (`{ ...item }`), or build a new array with `map`"],
  [/changing an array while looping over it/, "loop over a copy (`for (const x of [...xs])`), or collect the changes in a new array"],
  [/must start as a new array or object/, `start it as a literal or a copy: ${COPY}`],
  [/can't be passed around or stored here/, "store or pass a copy (`[...xs]`, `{ ...obj }`), made after the last change"],
  [/assignment inside an array callback/, "return `false` (or `true` for `some`) from an `every`/`some` callback and set the variable from the result (`const bad = !xs.every(x => …)`), or use a `for...of` loop or `forEach`, which can update an outer variable"],
  [/assignment inside a nested function/, "move the assignment out of the nested function: a `for...of` loop or a `forEach` callback can update an outer variable, and `reduce` can carry a running value"],
  [/assignment to module-level state/, "keep the state in a local variable and return the new value"],
  [/changing a nested array/, "assign a new array to the field (`c.items = [...c.items, v]`)"],
  [/writing to a nested field/, "replace the inner object (`a.b = { ...a.b, c: v }`)"],
  [/writing to a nested element/, "assign a whole new inner array (`grid[i] = [...grid[i].slice(0, j), v, ...grid[i].slice(j + 1)]`)"],
  [/^this write is not supported yet/, ({ node }) => calledMethod(node)],
  [/^this write is not supported yet|assigning to a field or element is not supported yet/, "assign to a local variable, or to a field or element of one (`x.f = v`, `xs[i] = v`)"],
  [/only `=` is supported on a field or element/, "write `x.f = x.f + v` instead of `x.f += v`"],
  [/assigning to a variable inside its own null check/, "assign the new value to another variable"],
  [/this assignment operator is not supported yet/, "write it out with `=` (`x = x ?? v`, `x = x || v`)"],
  [/is not assigned on every path|may be read before it is assigned/, "give it an initial value, or assign it on every path before the read"],
  [/is never assigned/, "give it a value or remove it"],
  [/is assigned values of different types/, "write its type (`let x: T;`)"],
  [/a declaration without a value needs a plain name/, "give it a value, or write `let x: T;` with a plain name"],
  [/a declaration without a value can't hold/, "start it with a value (`let x: T | null = null;`)"],
  [/`var` is not supported/, "use `let` or `const`"],
  [/^this statement is not supported yet/, "write the line as an assignment, an update (`i++`), or a call"],
  [/this statement has no effect/, "remove the statement"],

  // errors
  [/only `throw new SomeError|only `throw new Error\(message\)`/, "throw `new Error(message)` or another built-in error class"],
  [/a [\w -]+ inside a thrown error's arguments/, "compute the message first (`const m = f(xs)`), then `throw new Error(m)`"],
  [/a subclass whose constructor only initializes the error instance/, "throw a built-in error (`new Error(m)`, `new RangeError(m)`), or limit the constructor to primitive initialization of the error instance"],
  [/an error with options/, "drop the second argument (`new Error(message)`)"],
  [/the message of a thrown error must be a string/, "pass a string (`new Error(`bad ${x}`)`)"],
  [/`finally` that returns, jumps or assigns/, "keep `return`, `break` and assignments to outer variables out of `finally`"],
  [/`finally` is not supported yet/, none("`finally` only works in `async` code; move the cleanup after the `try` if it can't throw")],
  [/reading the caught value is not supported yet/, "drop the variable (`catch { ... }`)"],
  [/assigning to an outer variable inside `try`/, "return from the `try` and the `catch`, or assign after the `try`"],
  [/`try` must either always return or never return/, "make every path through `try` and `catch` return, or none"],
  [/a destructured catch variable/, "catch a plain name (`catch (e)`) and read `e.message`"],
  [/of a caught error is not supported; only/, "read only `message` and `name` of the caught error"],
  [/`instanceof` is only supported/, "test a `kind` field instead of the class"],

  // loops
  [/`for await`/, "`await` inside a plain `for...of` loop"],
  [/`for\.\.\.of` is only supported on arrays and sets/, "loop over an array or a `Set`; a `Map` can't be iterated yet, so keep its keys in an array"],
  [/`for\.\.\.of` needs a plain variable/, "loop with a plain name (`for (const entry of xs)`) and read its fields inside"],
  [/a `for` loop needs|this `for` update/, "write `for (let i = 0; i < n; i++)`, or `for (; i < n; i++)` over a `let` declared before the loop (the update can be `i++`, `i--`, `i += k` or `i = ...`)"],

  // enums
  [/string `enum` members are not supported/, "replace the `enum` with a string-literal union (`type T = \"a\" | \"b\"`) and compare with the strings"],
  [/an `enum` member whose value is computed/, "give each member a number literal (`A = 1`) or leave it to count up from the one before"],
  [/an `enum` declared with `declare`/, "declare the `enum` in the package with its values, or use the numbers it stands for"],
  [/an `enum` is only supported through its members/, "read the members by name (`E.A`); the enum object itself (`Object.values(E)`, `E[n]`) has no model, so keep the values you iterate in an array"],
  [/is not a member of this `enum`/, "read a member the `enum` declares"],

  // `unknown` parameters read by type tests
  [/`unknown` is only supported as the type of a function's own parameter/, "take the value as a required parameter typed `unknown` and only test it; return, store or collect values of a concrete type"],
  [/an `unknown` value is only read by/, "test the value with `typeof v === \"string\"`, `v instanceof Date` or `v == null`; a function that uses the value itself should take it with a concrete type (`string | number`)"],
  [/an `unknown` value is only compared with `null` or `undefined`/, "compare it only with `null` or `undefined`; compare values once they have a concrete type"],
  [/`instanceof` on an `unknown` value is only supported with a built-in class/, "test against a built-in class (`Date`, `Map`, `Uint8Array`, …) named directly or as `globalThis.C`; for a class of your own, give the parameter that class's type"],
  [/`typeof` on an `unknown` value is only supported compared/, "write `typeof v === \"string\"` (or `!==`) against a string literal"],
  [/an optional or defaulted `unknown` parameter/, "make the parameter required: `unknown` already admits `undefined`, so a caller passes it explicitly"],
  [/only an `unknown` parameter can be passed where `unknown` is expected/, "pass the `unknown` parameter itself, or give the callee's parameter a concrete type"],

  // null checks and conditions
  [/only a variable or field can be tested against null/, "store the value in a `const` and test that"],
  [/this null check is always false|can't tell `null` from `undefined`/, "use `== null` or `!= null`, which cover both"],
  [/the nullish value must be on the right/, "write `x === null`, with `null` or `undefined` on the right"],
  [/this field can't be null here/, "drop the check; the type says the field is never `null`"],
  [/this (kind of )?null check is not supported yet/, NULL_FIRST],
  [/`null` where the type doesn't allow it/, "add `| null` to the type"],
  [/this `&&` or `\|\|` is not supported here|`&&` on a value that may be/, `use \`??\`, or ${NULL_FIRST}`],
  [/this value is always truthy/, "remove the test, or compare with `null` if the type should allow it"],
  [/truthiness of this type/, "compare explicitly (`x !== null`, `xs.length > 0`, `n !== 0`)"],
  [/`===` is only supported on/, "compare a field (`a.id === b.id`) or the values' string form"],

  // switch
  [/`default` must be the last case/, "move `default` to the end"],
  [/a case that shares `default`/, "give `default` its own body"],
  [/an empty last case|an empty `default`/, "give it a body (`break` or `return`), or remove it"],
  [/falling through to the next case/, "end each non-empty case with `return`, `throw` or `break`, repeating shared code"],
  [/only a final `break` is supported in a case/, "end the case with one `break`, and use `if`/`else` inside instead of an earlier `break`"],
  [/`switch` on this expression|`\?\.` on an expression/, "store the value in a `const` first (`const k = xs[0].kind; switch (k)`)"],
  [/`switch` on `\.kind` needs|`switch` needs a tagged union/, "use `if`/`else` comparisons, or give the value a string-literal union or tagged union type"],
  [/case labels must be string literals/, "write the labels as string literals, or use `if`/`else`"],

  // values and expressions
  [/is used as a `/, "write the target type where the value is created (`const c: B = { ... }`)"],
  [/tuple keys are not supported because JavaScript compares object keys by identity/, "key the `Map` or `Set` by a primitive (`id`, index or name), not by the tuple object"],
  [/on a tuple compares object identity/, "compare the fixed elements (`a[0] === b[0] && a[1] === b[1]`) or destructure both tuples; JavaScript `===` on arrays is object identity"],
  [/rest and variadic tuple elements are not supported/, "use fixed-length tuple elements only (`readonly [A, B]`); move a variable-length tail into a separate array or use an interface"],
  [/optional tuple elements are not supported/, "write every element (`[A, B]`), or use an interface with optional named fields"],
  [/tuple indexes must be integer literals/, "read the element with a literal index (`pair[0]`) or destructure the tuple (`const [a, b] = pair`)"],
  [/tuple index .* is outside the fixed tuple length/, "read an index inside the tuple's arity, or destructure the tuple"],
  [/mutation of a fixed tuple is not supported/, "build a new tuple (`const next: readonly [A, B] = [value, pair[1]]`) and return it"],
  [/rest tuple destructuring is not supported/, "destructure the fixed slots (`const [a, b] = pair`); move a variable tail into a separate array"],
  [/default values in tuple destructuring are not supported/, "destructure the fixed slots plainly and apply the fallback afterwards (`const a = x ?? fallback`)"],
  [/tuple destructuring index .* is outside the fixed tuple length/, "destructure only slots inside the tuple's arity"],
  [/this tuple destructuring shape is not supported yet|only names, holes and nested fixed-tuple patterns are supported in tuple destructuring/, "use names, holes and nested fixed-tuple patterns only (`const [, b] = pair`)"],
  [/array destructuring is only supported on fixed-length tuples/, "read array elements by index (`xs[0]`); destructuring is only supported on fixed-length tuples"],
  [/a fixed-tuple literal must write exactly the tuple's elements/, "write exactly one expression for every tuple element"],
  [/holes and spreads are not supported in a fixed-tuple literal/, "write every tuple element out literally"],
  [/this array literal has no array or fixed-tuple type/, "write the array or tuple type where the literal is created (`const p: readonly [number, string] = [1, \"x\"]`)"],
  [/`\?\.\[\]` on a tuple is not supported yet/, "tuples always have their fixed slots; read the element plainly (`pair[0]`)"],
  [/is not supported on tuples yet/, "read tuple elements with a literal index or destructure them; tuple methods stay refused"],
  [/this tuple shape is not supported yet/, "use fixed required elements only; labels and `readonly` are accepted, optional/rest/variadic elements are not"],
  [/arrays with holes/, "write every element out"],
  [/only arrays and sets can be spread/, "spread only arrays and sets (`[...xs]`), or list the elements"],
  [/only an empty `new Map\(\)`/, "start with `new Map()` and `set` the entries in a loop"],
  [/an object literal needs a declared type/, "write its type (`const p: Point = { ... }`, or the function's return type)"],
  [/a spread must come first/, "put `...base` before the other properties"],
  [/spreading a value with an index signature/, "declare the value as `Record<string, V>` with no other fields and copy it whole (`{ ...r }`), or copy the named fields one by one"],
  [/this kind of property is not supported yet/, "write `name: value` or the shorthand `name`; no methods, getters or computed keys"],
  [/a union value needs a literal `kind`/, "write `kind` as a string literal in the object (`{ kind: \"circle\", r }`)"],
  [/`\[\]` is only supported on arrays/, "use a `Map` and `m.get(k)`, or read the field by name"],
  [/`\?\.` is only supported on fields|optional calls|`\?\.` is not supported yet/, NULL_FIRST],
  [/type assertions/, "remove the `as` or `satisfies` and write the type where the value is created, or test it (`if (x.kind === ...)`); `as const`, a cast to a compatible type, or to a `| null`/`undefined` form the value can be checked against (like `x!`) is fine"],
  [/a type assertion can't trade `null` for `undefined`/, "cast to the nullish value the type already has (`as number | undefined`), or assert presence with `x!`"],
  [/a type assertion on a literal/, "write the full type where the literal is declared (`const o: T = { ... }`); a literal can't claim fields it doesn't set"],
  [/this operator is not supported/, "use `+ - * / %`, comparisons, `!`, `&&`, `||` and `??`; write `a ** 2` as `a * a`; bitwise operators, `in` and unary `+` have no model yet"],
  [/`\+` between a string and another type/, "use a template (`${text}${n}`)"],
  [/mixing `number` and `bigint`/, "keep both sides the same type"],
  [/only `number` operands are supported here/, "keep both operands `number`"],
  [/can't go in a template, because it isn't known which word prints/, "use `${x ?? \"\"}`, or test for `null` first"],
  [/only strings, numbers, booleans and their optional forms can go in a template/, "put a string, number or boolean in the template (a field, or `xs.join(\",\")`)"],
  [/is not declared in the translated code/, "pass the value as a parameter, or import it from a file of the package"],
  [/functions as values/, FUNCTION],
  [/this field isn't available in this case/, "read the field in a `case` whose member declares it"],
  [/reading a field of a union outside a `switch`/, "read it inside `switch (x.kind)`, in each case"],
  [/read through an index signature/, "declare the field in the interface, or drop the named fields and use `Record<string, T>`"],
  [/whose fields and methods can't be read/, "pass the plain values the function needs instead of the object"],

  // calls
  [/`Promise\.\w+` is not supported/, none("concurrency has no model yet; awaiting the calls one after another is a different program")],
  [/on a promise is not supported yet; use `await`|returns a promise that is never awaited|is called without `await`/, "`await` the call where it is made"],
  [/is a call on an opaque/, "list the method under `effects` in proofci.yaml, as the reason says"],
  [/this `await` is (not on an `async` function|on a function with no source)/, "list the awaited call under `effects` in proofci.yaml (see docs/typescript.md#listing-the-outside-world)"],
  [/this call isn't to a function the translator can see|this function has no source in the package/, ctx => callHint(ctx) ?? PACKAGE],
  [/a method call on a .* receiver is only supported/, "methods dispatch on strings, arrays, `Map`/`Set` and string-literal unions — for another union or a `T | undefined` receiver, `switch` on the members or guard the `undefined` case first"],
  [/`await` on a call to a function that isn't `async`/, "remove the `await`"],
  [/`await` outside an `async` function/, "mark the function `async` with a `Promise<T>` return type"],
  [/`await` is only supported on a call/, "await the call where it is made (`await f(x)`), not a stored promise"],
  [/too many arguments/, "pass only the parameters the function declares"],
  [/a missing argument/, "pass every argument, or give the parameter a default or `?`"],
  [/a `null` argument where the parameter has a default/, "pass `undefined` (it takes the default) or the real value — `null` would reach the parameter but the model would read it as absent"],
  [/is generic in a way that can't be assumed yet|has a type parameter with a bound, so it can't be assumed yet/, none("only generic functions whose type parameters have no bound can be listed")],
  [/is generic, so it can't be|takes a rest parameter, so it can't be|a call through an object or a function-typed parameter/, none("such calls can't be assumed or listed as effects")],
  [/has the signature .*, but `(assumes|effects)` lists/, "copy the signature the compiler reports into proofci.yaml (a policy change, so a maintainer approves it), or change the code back"],
  [/takes no arguments, so it can't be a function of its inputs/, "call it outside and pass its result in as a parameter"],
  [/narrowing `any` is only supported|`narrowed`|`signature` could not be read/, "fix the `effects` entry in proofci.yaml as the reason says"],
  [/is only supported as its own statement/, "read what you need before the call, then call it on its own line (`const last = xs[xs.length - 1]; xs.pop();`, `xs.push(v); const n = xs.length;`)"],
  [/a type parameter could be an object/, "bound the type parameter to primitives (`T extends string | number`), or compare a field"],
  [/with a start index is not supported yet/, "search a slice (`xs.slice(i).includes(v)`; for `indexOf`, add `i` to `xs.slice(i).indexOf(v)` when it isn't -1)"],
  [/on objects compares identity/, "compare a field (`xs.some(x => x.id === y.id)`)"],
  [/`join` is only supported on strings/, "map to strings first (`xs.map(x => `${x}`).join(\",\")`)"],
  [/only `concat` of one array/, "spread instead (`[...a, ...b, ...c]`)"],
  [/`reduce` needs an initial value/, "pass an initial value (`xs.reduce((a, b) => a + b, 0)`); an empty array then gives it instead of throwing"],
  [/^the regular expression uses .*, which has no model/, "keep to code units, classes (`[a-z]`, `\\d`, `\\w`, `\\s`), `.`, `^`, `$`, `*`, `+`, `?`, `|` and groups, with the flags `i` and `g` at most; or use string methods"],
  [/a regular expression is only supported as a literal or a `const` set to one/, "write the regular expression literal at the call, or in a `const` (`const DIGITS = /^\\d+$/;`)"],
  [/a named regular expression is only supported when the module uses it only with/, "keep the `const` unexported and use it only as `R.test(s)` or as the pattern of `replace`, `replaceAll`, `split` or `match`; or write the literal at the call"],
  [/depends on its `lastIndex`/, "drop the `g` flag: `test` doesn't need it"],
  [/on a regular expression with capturing groups/, "make the groups non-capturing (`(?:a|b)`)"],
  [/`replaceAll` needs a regular expression with the flag `g`/, "add the `g` flag; without it JavaScript throws"],
  [/`match` with a regular expression is only supported compared with `null`/, "use `re.test(s)`, or compare `s.match(re)` with `null`"],
  [/with a regular expression is only supported with a string replacement and no limit/, "pass a string replacement (a replacement function has no model yet) and no `split` limit"],
  [/`test` is only supported with one string/, "pass one string: `re.test(s)`"],
  [/is only supported with a string here, because it would otherwise take a regular expression/, `pass a string; ${REGEX}`],
  [/with (these )?arguments is not supported yet/, "call it with the arguments listed for strings in docs/typescript.md"],
  [/only an inline function is supported here/, "write the callback inline (`xs.map(x => g(x))`)"],
  [/this function must take exactly \S+ parameter/, "drop the extra parameters; for an index, use a `for` loop over the indices"],
  // Effect (`effect` package, phase 1: `R = never`; phase 2 adds services)
  [/services \(`R ≠ never`\) are not supported/, "list the services under `effects` as `service: <file>::<Tag>` entries, or keep the function to `Effect<A, E, never>` and provide services at the edge"],
  [/asks for the service `.*`, which `effects` doesn't list|asks for a service `effects` doesn't list/, "list the tag under `effects` in proofci.yaml as `service: <file>::<Tag>` (a policy change a maintainer approves), then list the methods it calls as `method: <Tag>#<name>` entries"],
  [/is a call on the service `.*`, which `effects` doesn't list/, "list it under `effects` as `method: <Tag>#<name>` with the method's `Effect<A, E>` signature (a policy change a maintainer approves)"],
  [/`R` may only ask for `Context.Service`\/`Context.Tag` services/, "only `Context.Service`/`Context.Tag` requirements listed under `effects` are supported — provide anything else at the edge"],
  [/asks for a service — `effects` needs a `service:` entry/, "give the values as parameters, or make the tag a `Context.Service`/`Context.Tag` listed under `effects` as `service:`"],
  [/`Effect\.service` takes one service tag/, "call it as `Effect.service(Tag)` with exactly one argument"],
  [/`Effect\.service` takes a `Context\.Service`\/`Context\.Tag` tag/, "pass the service tag class itself (e.g. `Effect.service(Store)`), or use `yield* Store` in a generator"],
  [/`Effect\.\w+` takes a name and then the generator|`Effect\.fn` takes a name and then the generator/, "write `Effect.fn(\"name\")(function* (args) { … })`"],
  [/`Effect\.\w+` can't be chained further/, "pass combinators as extra arguments (`Effect.fn(\"f\")(body, Effect.map(f), …)`), not as another call"],
  [/`Effect\.\w+` needs a generator function/, "pass a `function*`"],
  [/`Effect\.\w+` declares a function/, "use it as `const f = Effect.fn(\"f\")(function* () {…})` at module level"],
  [/`TaggedError` fields must be plain `name: Schema\.X` entries/, "declare each field as `name: Schema.String` (or another leaf schema)"],
  [/`TaggedError` fields must be plain `name: T` entries/, "declare each field as `name: type`"],
  [/`Schema\.Array` of an optional field is not supported yet/, "make the field required, or use `Schema.optional(Schema.Array(…))`"],
  [/`Schema\.\w+` is not supported as a `TaggedError` field yet/, "use a leaf schema (`Schema.String`, `Schema.Number`, `Schema.Boolean`, `Schema.Literal`) or a small record or array of them"],
  [/`Schema\.Literals` must hold string or number literals only/, "list only `Schema.Literals` of one kind (all strings or all numbers), or use `Schema.String`/`Schema.Number`"],
  [/a union of different `Effect` results or failures is not supported yet/, "give each branch the same `Effect<…>` result and failure types, or move the differing cases behind a helper"],
  [/the error type `.*` is not a `Schema\.TaggedError` or `Data\.TaggedError` class|a typed failure must be a `Schema\.TaggedError` or `Data\.TaggedError` instance/, "declare the failure as `class E extends Schema.TaggedError<E>()(\"E\", {…})` or `Data.TaggedError`, and fail with `new E({…})`"],
  [/`new \w+` needs a value for `\w+`/, "pass every declared field of the `TaggedError`"],
  [/can't be read as if nothing else ran between its `yield\*`s/, "keep each read and write in the same order between `yield*`s, or lift the pure part into a function without `yield*`"],
  [/an `Effect` can't be used as a value/, "`yield*` it inside `Effect.gen`/`Effect.fn`, apply combinators with `.pipe`, or return it"],
  [/`await` on an `Effect`/, "use `yield*` inside `Effect.gen`/`Effect.fn` code, or run the effect at the edge (`Effect.runPromise`)"],
  [/resolves `effect` .* but the model is pinned/, "pin `effect` to the version the model is written against (`effect@4.1.x`) in package.json"],
  [/unrecognised `effect` package/, "install the official `effect@4.1.5` package — the installed `effect` is the comparison's oracle, so it must match the release byte for byte"],
  [/is observability —/, "keep the default logger — `Effect.log*`, `withSpan` and `annotate*` are modelled as no-ops"],
  [/use `yield\*` in `Effect` code, not `await`/, "write `yield* e` instead of `await e`"],
  [/`Effect\.\w+` is only supported inside a function that returns an `Effect`|this call returns an `Effect`, which only functions returning an `Effect` can use/, "wrap the code in `Effect.gen`/`Effect.fn` so the function returns an `Effect`, or call a plain function"],
  [/this expression doesn't make a supported `Effect`/, "build it with `Effect.succeed`, `Effect.fail`, `Effect.sync`, `Effect.gen`, `Effect.fn`, `.pipe` combinators, `Effect.all`, `Effect.forEach`, `Effect.orDie`, `Effect.die` or a `TaggedError` failure"],
  [/`pipe` here applies to an `Effect`/, "pipe `Effect` combinators (`Effect.map(f)`, `Effect.catchTag(\"E\", h)`) over an `Effect`"],
  [/`pipe` stages must be `Effect` combinators/, "use `Effect.map`, `Effect.flatMap`, `Effect.tap`, `Effect.andThen`, `Effect.as`, `Effect.zip`, `Effect.zipWith`, `Effect.catch`, `Effect.catchTag`, `Effect.catchTags`, `Effect.orElse`, `Effect.orElseSucceed`, `Effect.mapError` or `Effect.orDie`"],
  [/`Effect\.\w+` is not a combinator — it produces an `Effect`/, "producers (`Effect.succeed`, `Effect.gen`, `Effect.all`) make an `Effect` — put combinators like `Effect.map(f)` in the chain"],
  [/`Effect\.\w+` is a combinator — apply it/, "apply it in `effect.pipe(Effect.x(…))` or as `Effect.x(effect, …)`"],
  [/`Effect\.succeed` takes one argument/, "pass one value"],
  [/`Effect\.fail` takes one argument/, "pass one `TaggedError` value"],
  [/`Effect\.sync` takes a `\(\) =>` thunk/, "write `Effect.sync(() => e)`"],
  [/`Effect\.suspend` takes a `\(\) => Effect` thunk/, "write `Effect.suspend(() => eff)`"],
  [/`Effect\.orDie` takes one `Effect`/, "apply it to one `Effect` (`Effect.orDie(effect)`)"],
  [/`Effect\.orElse` takes a `\(\) => Effect` thunk/, "write `Effect.orElse(() => eff)`"],
  [/`Effect\.orElseSucceed` takes an `\(error\) => …` function/, "write `Effect.orElseSucceed(error => value)`"],
  [/`Effect\.zip` takes two `Effect`s/, "write `Effect.zip(a, b)`"],
  [/`Effect\.failSync` takes a `\(\) => TaggedError` thunk/, "write `Effect.failSync(() => new E({…}))`"],
  [/`Effect\.failSync` must produce one `TaggedError`, not a union/, "fail with one declared `TaggedError` — use `Effect.fail(new E({…}))` when the tag varies"],
  [/`Effect\.filterOrDie` takes an `Effect` and a predicate/, "write `Effect.filterOrDie(effect, x => p)`"],
  [/`Effect\.forEach` takes an array and a function/, "write `Effect.forEach(xs, x => eff)`"],
  [/`Effect\.gen` takes a `function\*`/, "write `Effect.gen(function* () { yield* eff; … })`"],
  [/`Effect\.andThen` takes an argument/, "pass the next `Effect` or value"],
  [/`Effect\.catchTag` takes a tag string and a handler/, "write `Effect.catchTag(\"E\", e => eff)`"],
  [/`Effect\.catchTags` keys must be tag names/, "key it by the declared `_tag`s (`Effect.catchTags({ E: e => eff })`)"],
  [/`Effect\.catchTags` takes `{ Tag: handler }`/, "write `Effect.catchTags({ Tag: e => eff })`"],
  [/`Effect\.tap` takes a function or an `Effect`/, "write `Effect.tap(x => …)` or `Effect.tap(eff)`"],
  [/a `\(\) =>` thunk is expected here/, "wrap the expression in `() => …`"],
  [/a `Schema\.Defect` field (is only supported|needs)/, "pass the caught error object through unchanged (`cause: cause`); other defect payloads have no modeled exception representation yet"],
  [/`Effect\.(promise|tryPromise)` takes one zero-argument thunk|`Effect\.\w+`.*(zero-argument thunk|AbortSignal|plain zero-argument thunk|thunk must|only wraps a call|declared operation has no resolved signature|wraps a promise operation)/, "wrap exactly one declared `effects` promise call (`Effect.tryPromise({ try: () => getCount(id), catch: u => new E({…}) })`); move other work outside the constructor"],
  [/`Effect\.tryPromise` (takes|needs|without)|`Effect\.tryPromise`'s `\w+` is not supported/, "write `Effect.tryPromise({ try: () => declaredOperation(args), catch: u => new TaggedError({…}) })`"],
  [/`Effect\.\w+`'s operation receiver and arguments must be pure values/, "use a pure argument such as a parameter or string concatenation. Keep potentially throwing work inside the effect so it runs at the same time and retains its error handler"],
  [/`Effect\.\w+`'s (operation|rejection mapper) captures `.*`.*object data whose contents can change/, "copy primitive fields into `const`s before constructing the effect and never write those copies; object references are not snapshots, and a method operation must capture the explicit opaque receiver itself rather than a wrapper containing it"],
  [/`Effect\.\w+`'s (operation|rejection mapper) captures `.*`.*deferred closure can reach mutable state, a reference cycle, or an unsupported constructor/, "use only pure helper functions, stable aliases, and plain TaggedError constructors in deferred promise callbacks; remove constructors, static state, mutable captures, and reference cycles"],
  [/`Effect\.\w+`'s (operation|rejection mapper) captures `.*`, which can change before the (promise|mapper) runs/, "copy primitive fields into `const`s before constructing the effect and never write those copies; object references are not snapshots, and a method operation must capture the explicit opaque receiver itself rather than a wrapper containing it"],
  [/`Effect\.try` takes `{ try: \(\) => …, catch: u => … }`/, "write `Effect.try({ try: () => e, catch: u => new E({…}) })`, or `Effect.try(() => e)`"],
  [/`Effect\.try`'s `\w+` is not supported yet/, "use `{ try: () => e, catch: u => new TaggedError(…) }`"],
  [/`Effect\.try`'s `catch` is a `u => new TaggedError\(…\)` function/, "write `catch: u => new E({…})`"],
  [/`Effect\.try`'s `catch` must produce a `TaggedError`/, "return a `TaggedError` instance from `catch`"],
  [/a `catch(Tag)?` handler is `\(error\) => …`/, "write the handler as `e => eff`"],
  [/`catchTag\(".*"\)` doesn't match the handler's `TaggedError`/, "catch the tag the handler's `TaggedError` class declares, or handle the class the tag names"],
  [/`Effect\.mapError` takes a `e => TaggedError` function/, "write `Effect.mapError(e => new E({…}))`"],
  [/`Effect\.mapError` must return one `TaggedError`, not a union/, "map to one declared `TaggedError`"],
  [/`Effect\.orElseFail` takes a `\(\) => TaggedError` thunk/, "write `Effect.orElseFail(() => new E({…}))`"],
  [/`Effect\.orElseFail` must produce one `TaggedError`, not a union/, "fail with one declared `TaggedError`"],
  [/a `\(\) => Effect` thunk is expected here/, "wrap it as `() => eff`"],
  [/`Effect\.all` takes (one array or|an array of `Effect`s or a) `\{ key: Effect \}` record|`Effect\.all` takes `{ key: Effect }` properties|`Effect\.all` takes an array literal of `Effect`s for now|`Effect\.all`'s record needs `Effect` properties|`Effect\.all`'s record needs an `Effect<\{ key: T \}>` result/, "write `Effect.all([a, b])` or `Effect.all({ key: eff })`"],
  [/`yield\*` is only supported inside `Effect` code/, "use it inside `Effect.gen`/`Effect.fn`"],
  [/`yield\*` needs a generator/, "write it inside `Effect.gen(function* () {…})` or `Effect.fn`"],
  [/only `yield\*` is supported; a bare `yield`/, "write `yield*`"],
  [/`yield\*` needs an `Effect`/, "`yield*` an `Effect` value or a `TaggedError` failure"],
  [/`yield\*` is only supported on an `Effect`/, "`yield*` an `Effect` or a `TaggedError` value; service tags come with services"],
  [/only sequential `Effect\.forEach` is supported/, "run effects one after another (`Effect.forEach`, `Effect.all`); concurrency is a later phase"],
  // Phase 5, the boundary: absent values, `Option` values and declared schema decoding
  [/`yield\*` on an `Option` or `Result` — effect 4 no longer makes them yieldable/, "write `yield* Effect.fromOption(o)` (an absent value fails with `NoSuchElementError`); for a `Result`, return an `Effect` that fails with the `TaggedError` instead"],
  [/an `Option<never>` has no value type|`Option\.none\(\)` needs its value type/, "write the value type out: `Option.none<number>()`, or give the binding a written `Option<T>` type"],
  [/an `Option` of a value that can itself be `null` or `undefined`|`Option\.fromUndefinedOr` of a value that can be `null`/, "keep `null`/`undefined` out of the `Option`'s value type — `Option.fromNullishOr(x)` turns both into `Option.none()`"],
  [/`Option\.\w+` takes one (value|`Option`)/, "pass exactly one argument — `Option.some(x)`, `Option.isSome(o)`"],
  [/`Option\.\w+` is not supported yet/, "use `Option.some`, `Option.none`, `Option.fromNullishOr`, `Option.isSome`/`isNone` or `Option.getOrUndefined`, or turn the `Option` into an `Effect` with `Effect.fromOption(o)` and handle `NoSuchElementError`"],
  [/`Effect\.fromOption` here takes an `Option` value|`Effect\.fromOption` with an `onNone` thunk/, "write `Effect.fromOption(option)` and map the failure with `Effect.mapError(() => new E({…}))` or `catchTag(\"NoSuchElementError\", …)`"],
  [/`Effect\.\w+`'s failure type is not `NoSuchElementError`/, "let the effect fail with `NoSuchElementError` (the type `Effect.fromNullishOr`/`fromOption` give it), then map or catch it"],
  [/`Effect\.\w+` converts to `Either`\/`Option`/, "keep the value an `Effect` — `Effect.fromOption(o)`/`Effect.fromNullishOr(x)` move an absent value onto the failure channel as `NoSuchElementError`"],
  [/`Effect\.\w+` lifts a `Result` value/, "return an `Effect` that fails with the `TaggedError` (`Effect.fail(new E({…}))`) instead of building a `Result` first"],
  [/`Schema\.\w+` throws on a bad input|`Schema\.\w+` returns an `(Exit|Option|Result|Promise)`|`Schema\.\w+` is not the effect 4 decoding API/, "use the `Effect` form (`Schema.decodeUnknownEffect(S)(input)` / `Schema.encodeEffect(S)(value)`) inside `Effect` code, with a `decode:`/`encode:` effects entry naming the schema"],
  [/`Schema\.\w+\(\w+\)` is an outside operation `effects` doesn't list/, "list the schema under `effects` as `decode: <file>::<Schema>` (or `encode:`) — a policy change a maintainer approves; the decode is then an operation the world answers with a value of the schema's type or a `SchemaError`"],
  [/`Schema\.\w+` takes a schema constant by name|`Schema\.\w+`'s schema must be a module-level `const`/, "declare the schema as a module-level `const Body = Schema.Struct({…})` and pass it by name: `Schema.decodeUnknownEffect(Body)(input)`"],
  [/`Schema\.\w+\(\w+\)` must be applied to|`Schema\.\w+\(schema\)` must be applied to its input/, "apply the decoder where it is built: `Schema.decodeUnknownEffect(Body)(input)` (for `flatMap`, `Effect.flatMap(x => Schema.decodeUnknownEffect(Body)(x))`)"],
  [/`Schema\.\w+` must make an `Effect` here|`Schema\.\w+` is only supported inside a function that returns an `Effect`/, "decode inside `Effect` code: `const body = yield* Schema.decodeUnknownEffect(Body)(input)`"],
  [/is \w+d from `.*` elsewhere and `.*` here — one `\w+:` entry/, "decode one schema from one input type, or give the second use its own schema constant and entry"],
  [/is a schema call — only `Schema\.TaggedError`/, "keep schema construction at module level; inside checked code only `Schema.decodeUnknownEffect`/`decodeEffect`/`encodeEffect`/`encodeUnknownEffect` on a declared schema translate"],
  [/`Effect\.\w+` is not supported yet/, none("this `Effect` member is outside phase 1 — services (`R`), `Stream`, `Fiber`, `Ref`, `Schedule`/`retry`, `Cause` inspection, `Layer` and `run*` inside translated code")],
  // `bignumber.js` / `MathBN` (Js.Dec)
  [/resolves `bignumber\.js` .* but the model is pinned/, "pin `bignumber.js` to the version the model is written against (`bignumber.js@11.1.x`) in package.json"],
  [/unrecognised `bignumber\.js` package/, "install the official `bignumber.js@11.1.5` package — the installed `bignumber.js` is the comparison's oracle, so it must match the release byte for byte"],
  [/call configures `bignumber\.js`/, "keep `bignumber.js` under its defaults (DECIMAL_PLACES 20, ROUND_HALF_UP) — the model pins the global state, so `config`/`clone` can't reach checked code"],
  [/`pow` exponent .* is not an integer/, "use a whole-number exponent; fractional powers have no exact decimal model"],
  [/a `bignumber\.js` rounding mode must be/, "pass a `BigNumber.ROUND_*` constant or its literal value `0`–`8`"],
  [/`bignumber\.js` \w+ must be an integer/, "pass an integer `number`"],
  [/a `BigNumber` argument (must be|can't come from)/, "pass a `BigNumber`, a `string` or an integer `number`"],
  [/the `new BigNumber` constructor/, "pass exactly one value — a `BigNumber`, `string` or integer `number`"],
  [/on `BigNumber` values|on a `BigNumber`/, "use `.isEqualTo`/`.isNotEqualTo`/`.lt`/`.lte`/`.gt`/`.gte` — JavaScript's operators compare object identity or coerce through `toString`"],
  [/`(BigNumber|MathBN)\.\w+`/, none("this `bignumber.js`/`MathBN` member is outside the modelled subset — plus/minus/times/div/mod, comparisons and isZero/isNegative/isPositive/isInteger, decimalPlaces/dp, integerValue, toFixed/toNumber/toString, negated/abs, min/max, pow with integer exponents, BigNumber.min/max/sum and the MathBN totals wrappers are modelled")],
  [/^`async` is not supported yet/, "await the calls in a `for...of` loop; note that runs them one after another"],
  [/only (plain parameters|a plain parameter) (are|is) supported/, "give the callback plain parameter names and read fields inside"],
  [/^`(Math|Number)\.\w+` is not supported|is not supported (on arrays|on strings|here) yet|^`\w+` is not supported yet/, ctx => METHODS[method(ctx.message)] ?? KINDS[method(ctx.message)]
    ?? "use a supported method (see the Arrays, Strings and Numbers rows in docs/typescript.md), or a loop that computes the same result"],
];

const FALLBACK = "ProofCI has no hint for this reason yet; docs/typescript.md lists what the translator accepts";

export function hintFor(message, context = {}) {
  const text = message.split("\n")[0].replace(/^\S*:\d+: /, "");
  for (const [pattern, hint] of HINTS) {
    if (!pattern.test(text)) continue;
    let found;
    try {
      found = typeof hint === "function" ? hint({ ...context, message: text }) : hint;
    } catch {
      found = undefined;
    }
    if (found) return found;
  }
  return FALLBACK;
}

export function withHint(message, context) {
  return message.includes(`\n${PREFIX}`) ? message : `${message}\n${PREFIX}${hintFor(message, context)}`;
}

// A stable, machine-readable code for a refusal reason: `proofci scan` reports
// it next to the reason and hint so adopters can count missing features across
// repositories. Codes name the construct, never the user's identifier, so the
// same unsupported feature codes the same way in every repo. Treat them as an
// interface: add new codes, never rename or repurpose existing ones.
//
//   type-<name>          an unsupported built-in or well-known library type —
//                        only the names in NAMED_TYPES below (`type-any`,
//                        `type-date`, `type-promise`, `type-function`,
//                        `type-union`, `type-tuple`, `type-record`, ...)
//   type-named           any other named type: a class, interface or library
//                        object whose name would leak a repo identifier into
//                        the bucket
//   compile-error        TypeScript itself rejects the file
//   outside-package      code the translated package does not own
//   missing-types        parameter or return types not written out
//   null-check           a null/undefined test the translator can't read
//   optional-chain       `?.` or `??` chains
//   <construct>          a `` `X` is not supported yet`` refusal, X in kebab
//                        case (`typeof-expression`, `for-of`, `async`)
//   <fixed-string>       refusals the translator emits verbatim, listed in
//                        FIXED_STRING_CODES below
//   other                anything else; the reason text carries the detail

// Named types that keep their own `type-<name>` code. Any other named type —
// an adopter's class, interface or library object — maps to `type-named`, so
// `class Db` and `class User` share one bucket.
// Entries are in slugged form (what `slug()` produces), so `RegExp` is
// "reg-exp" and `ArrayBuffer` is "array-buffer".
const NAMED_TYPES = new Set([
  "any", "unknown", "date", "map", "set", "promise", "reg-exp", "error",
  "bigint", "symbol", "object", "function", "tuple", "union", "record",
  "weak-map", "weak-set", "array-buffer", "json",
]);

// Codes are a public interface: they are never renamed or repurposed, only
// added — `proofci gaps` ranks them across repositories. Every refusal the
// translator emits as a fixed string (no user identifier inside) gets an
// explicit entry here, matched on a distinctive substring of the reason's
// first line; add new refusals to this list rather than letting them fall
// through to the text-slug or `other` fallbacks.
const FIXED_STRING_CODES = [
  [/the type allows both `null` and `undefined`/, "nullish-conflation"],
  [/`null` argument where the parameter has a default/, "default-null-argument"],
  [/rest parameters are not supported/, "rest-parameters"],
  [/reading a module-level `let` or `var`/, "module-level-mutable"],
  [/string `enum` members are not supported/, "enum-string-member"],
  [/an `enum` member whose value is computed|is not a member of this `enum`/, "enum-computed-member"],
  [/an `enum` declared with `declare`/, "enum-ambient"],
  [/an `enum` is only supported through its members/, "enum-object"],
  [/`unknown` is only supported as the type of a function's own parameter|an optional or defaulted `unknown` parameter/, "type-unknown"],
  [/an `unknown` value is only read by|an `unknown` value is only compared with|only an `unknown` parameter can be passed/, "unknown-read"],
  [/`instanceof` on an `unknown` value|`typeof` on an `unknown` value/, "unknown-test"],
  [/`\[\]` is only supported on arrays/, "index-non-array"],
  [/has no Lean spelling yet/, "no-lean-spelling"],
  [/is not a plain field/, "not-plain-field"],
  [/isn't to a function the translator can see/, "unknown-callee"],
  [/a method call on a .* receiver is only supported/, "union-callee"],
  [/`Math\.\w+` is not supported/, "math-member"],
  [/record of dynamic keys is only built empty/, "record-literal"],
  [/assignment inside an array callback/, "assignment-in-array-callback"],
  [/a write inside a thrown error's arguments/, "throw-argument-write"],
  [/a call inside a thrown error's arguments/, "throw-argument-call"],
  [/a non-primitive value inside a thrown error's arguments/, "throw-argument-coercion"],
  [/a subclass whose constructor only initializes the error instance/, "throw-error-class"],
  // Effect (`effect` package, phase 1). Codes name the refused family; members
  // phase 2 may still support keep them.
  [/asks for the service .*`effects` doesn't list|asks for a service `effects` doesn't list/, "effect-service-undeclared"],
  [/is a call on the service `.*`, which `effects` doesn't list/, "effect-service-method"],
  [/`R` may only ask for `Context.Service`\/`Context.Tag` services/, "effect-requirements"],
  [/`Effect\.service` takes/, "effect-services"],
  [/asks for a service|is a service or layer|services \(`R ≠ never`\) are not supported yet/, "effect-services"],
  [/is a scoped resource or stream|`Stream` and `Channel` are not supported|is a stream/, "effect-stream"],
  [/runs effects concurrently or on a clock|only sequential `Effect\.forEach` is supported/, "effect-concurrency"],
  [/is concurrent or mutable state/, "effect-state"],
  [/inspects defects|inspects a `Cause`/, "effect-cause"],
  [/runs an effect — return the `Effect`/, "effect-run"],
  [/is an asynchronous effect|Effect\.(promise|tryPromise).*(`effects`|AbortSignal|UnknownError|zero-argument thunk|one declared|receiver and arguments)|`Effect\.\w+`'s (operation|rejection mapper) captures/, "effect-async"],
  [/converts to `Either`\/`Option`|builds an `Option`\/`Either`/, "effect-either-option"],
  // Phase 5, the boundary
  [/lifts a `Result` value/, "effect-result"],
  [/`yield\*` on an `Option` or `Result` — effect 4 no longer makes them yieldable/, "effect-yield-option"],
  [/an `Option<never>` has no value type|`Option\.none\(\)` needs its value type/, "effect-option-type"],
  [/an `Option` of a value that can itself be `null` or `undefined`|`Option\.fromUndefinedOr` of a value that can be `null`/, "effect-option-nullable"],
  [/`Option\.\w+` takes one|`Option\.\w+` is not supported yet/, "effect-option-member"],
  [/`Effect\.fromOption` here takes an `Option` value|`Effect\.fromOption` with an `onNone` thunk|failure type is not `NoSuchElementError`/, "effect-from-option"],
  [/`Schema\.\w+\(\w+\)` is an outside operation `effects` doesn't list/, "schema-decode-undeclared"],
  [/`Schema\.\w+` takes a schema constant by name|`Schema\.\w+`'s schema must be a module-level `const`/, "schema-decode-schema"],
  [/`Schema\.\w+\(\w+\)` must be applied to|`Schema\.\w+\(schema\)` must be applied to its input|`Schema\.\w+` must make an `Effect` here|`Schema\.\w+` is only supported inside a function that returns an `Effect`/, "schema-decode-form"],
  [/is \w+d from `.*` elsewhere and `.*` here — one `\w+:` entry/, "schema-decode-input-type"],
  [/`Schema\.\w+` throws on a bad input/, "schema-decode-sync"],
  [/`Schema\.\w+` returns an `(Exit|Option|Result|Promise)`/, "schema-decode-variant"],
  [/`Schema\.\w+` is not the effect 4 decoding API/, "schema-decode-legacy"],
  [/swaps the success and failure channels/, "effect-flip"],
  [/folds an `Effect` into a value/, "effect-match"],
  [/handles `Reason` errors/, "effect-reason"],
  [/catches by a predicate/, "effect-catch-if"],
  [/is a collection helper/, "effect-collection"],
  [/binds a name — use `yield\*`/, "effect-bind"],
  [/is observability/, "effect-observability"],
  [/inspects an `Effect`'s shape/, "effect-inspect"],
  [/of the `effect` package is not supported yet/, "effect-member"],
  [/resolves `effect` .*, but the model is pinned to effect/, "effect-version"],
  [/unrecognised `effect` package/, "effect-version"],
  [/union of different `Effect` results or failures/, "effect-union"],
  [/`Schema\.Literals` must hold string or number literals only/, "schema-literals"],
  // `bignumber.js` / `MathBN` (Js.Dec). The version checks, the global-state
  // calls, non-integer `pow` exponents and the rest of the unmodelled surface.
  [/resolves `bignumber\.js` .*, but the model is pinned to bignumber\.js/, "bignumber-version"],
  [/unrecognised `bignumber\.js` package/, "bignumber-version"],
  [/call configures `bignumber\.js`/, "bignumber-config"],
  [/`pow` exponent .* is not an integer/, "bignumber-pow"],
  [/`pow` exponent must be an integer|non-integer exponent/, "bignumber-pow"],
  [/the `BigNumber\.\w+` (static|method) (is not supported yet|takes)|the `MathBN\.\w+` method|the `new BigNumber` constructor|a `BigNumber` argument|a `bignumber\.js` rounding mode|on a `BigNumber`|on `BigNumber` values|the `bignumber\.js` \w+ must be an integer/, "bignumber-method"],
  [/tuple keys are not supported because JavaScript compares object keys by identity/, "tuple-key"],
  [/on a tuple compares object identity/, "tuple-identity"],
  [/rest and variadic tuple elements are not supported/, "tuple-variadic"],
  [/optional tuple elements are not supported/, "tuple-optional-element"],
  [/tuple indexes must be integer literals/, "tuple-dynamic-index"],
  [/tuple index .* is outside the fixed tuple length/, "tuple-index-out-of-range"],
  [/mutation of a fixed tuple is not supported/, "tuple-mutation"],
  [/rest tuple destructuring is not supported/, "tuple-destructuring-rest"],
  [/default values in tuple destructuring are not supported/, "tuple-destructuring-default"],
  [/tuple destructuring index .* is outside the fixed tuple length/, "tuple-destructuring-out-of-range"],
  [/this tuple destructuring shape is not supported yet|only names, holes and nested fixed-tuple patterns are supported in tuple destructuring/, "tuple-destructuring-shape"],
  [/array destructuring is only supported on fixed-length tuples/, "array-destructuring"],
  [/a fixed-tuple literal must write exactly the tuple's elements/, "tuple-literal-shape"],
  [/holes and spreads are not supported in a fixed-tuple literal/, "tuple-literal-shape"],
  [/`\?\.\[\]` on a tuple is not supported yet/, "tuple-optional-index"],
  [/is not supported on tuples yet/, "tuple-method"],
  [/this tuple shape is not supported yet/, "type-tuple"],
  [/^translator crash: /, "translator-crash"],
  // Overloads and remeda's `purry` dispatch
  [/is overloaded and this call resolves to its implementation signature/, "ambiguous-overload"],
  [/whose types aren't its implementation's, so the model doesn't cover it/, "unmodelled-overload"],
  [/is a remeda `lazy`\/`purryOn`-style dispatch helper/, "lazy-dispatch"],
  [/(call doesn't name an implementation function the translator can see|takes exactly|is only modelled when its (second|third) argument is `arguments\.length`|is only modelled when its `lazy` argument is a name|passes .* argument\(s\); the dispatch needs exactly|can only dispatch on the dispatcher's own parameters|declared signatures don't pick|declares no data-first overload|data-last overload doesn't return|is not the remeda .* helper|look-alike)/, "purry-dispatch"],
];

export function refusalCode(reason) {
  const text = reason.split("\n")[0].replace(/^\S*:\d+: /, "");
  const type = /^the type `([^`]+)` is not supported yet/s.exec(text)?.[1];
  if (type) {
    const head = type.trim();
    if (head.includes("=>")) return "type-function";
    if (head.includes(" | ")) return "type-union";
    if (head.startsWith("[")) return "type-tuple";
    const name = slug(head.replace(/<.*$/s, ""));
    return NAMED_TYPES.has(name) ? `type-${name}` : "type-named";
  }
  if (/TypeScript error:/.test(text)) return "compile-error";
  if (/outside the translated package/.test(text)) return "outside-package";
  if (/must write out their types|add .*:(?: parameter|return) types/.test(text)) return "missing-types";
  for (const [pattern, code] of FIXED_STRING_CODES) {
    if (pattern.test(text)) return code;
  }
  if (/null check|can't tell `null` from `undefined`/.test(text)) return "null-check";
  if (/\?\.|\?\?/.test(text)) return "optional-chain";
  // Reasons that name a variable or member map to stable codes — renaming the
  // parameter must not move the same refusal into another bucket.
  if (/is changed in place/.test(text)) return "in-place-mutation";
  if (/is used from both safe-integer and double code/.test(text)) return "mixed-number-modes";
  if (/is not assigned on every path/.test(text)) return "unassigned-on-path";
  if (/returns nothing/.test(text)) return "returns-nothing";
  const construct = /^`(\.?\w+)` (?:is not supported yet|is only supported|returns nothing|cannot|can't|is changed|is used)/.exec(text)?.[1];
  if (construct) return slug(construct.replace(/^\./, "method-"));
  if (/not supported yet/.test(text)) {
    const code = "unsupported-" + slug(text.replace(/`[^`]*`/g, "_").replace(/\d+/g, "N")
      .replace(/-is-not-supported-yet$/, "")).slice(0, 60).replace(/-+$/g, "");
    return code === "unsupported-" ? "other" : code;
  }
  return "other";
}

function slug(text) {
  return text
    .replace(/([a-z0-9])([A-Z])/g, "$1-$2")
    .toLowerCase()
    .replace(/[^a-z0-9]+/g, "-")
    .replace(/^-+|-+$/g, "")
    .replace(/^type-of-/, "typeof-");
}
