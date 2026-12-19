// Trusted shrink-controller protocol for the Lean-vs-Node differential.
//
// The controller itself executes no candidate code. It walks the same
// deterministic shrinker used for behaviour equivalence. Unknown evaluations
// are printed as encoded data requests; the Python driver evaluates one
// dependent wave inside the sandbox, feeds the verdicts back, and invokes this
// controller again. A persistent evaluation cache makes the repeated runs one
// exact continuation of a single shrink run.
import { readFileSync } from "node:fs";
import { decodeValue, encodeValue, minimizeCounterexample } from "./shrink-core.mjs";

const request = JSON.parse(readFileSync(process.argv[2], "utf8"));
const keyOf = tuple => JSON.stringify(tuple.map(encodeValue));
const cache = new Map(Object.entries(request.cache ?? {}));
const requests = [];
let order = 0;
let wave = 0;

const encoded = tuple => tuple.map(encodeValue);
const unknown = (tuple, kind, waveId = null) => {
  const key = keyOf(tuple);
  if (!requests.some(item => item.key === key))
    requests.push({ key, input: encoded(tuple), kind, ...(waveId === null ? {} : { wave: waveId }), order: order++ });
  return { differs: false, class: "unevaluated" };
};
const evaluate = async tuple => {
  const key = keyOf(tuple);
  if (cache.has(key)) return cache.get(key);
  return unknown(tuple, "sequential");
};
const evaluateBatch = async tuples => {
  const id = wave++;
  return tuples.map(tuple => {
    const key = keyOf(tuple);
    if (cache.has(key)) return cache.get(key);
    return unknown(tuple, "batch", id);
  });
};

const inputs = request.input.map(decodeValue);
const result = await minimizeCounterexample({
  params: request.params,
  inputs,
  failureClass: request.failureClass,
  maxSteps: request.maxSteps ?? 40,
  timeoutMs: null,
  waveSize: request.waveSize ?? 32,
  initialSteps: request.evaluatedCount ?? Object.keys(request.cache ?? {}).length,
  evaluationCache: cache,
  evaluate,
  evaluateBatch,
});
console.log(JSON.stringify({
  requests: requests.sort((a, b) => a.order - b.order),
  inputKey: keyOf(inputs),
  result: {
    key: keyOf(result.inputs),
    input: result.inputs.map(encodeValue),
    minimized: result.minimized,
    steps: result.steps,
    exhausted: result.exhausted,
    timedOut: result.timed_out,
    verdict: result.verdict ? { differs: result.verdict.differs === true, class: result.verdict.class ?? "same" } : null,
  },
}));
