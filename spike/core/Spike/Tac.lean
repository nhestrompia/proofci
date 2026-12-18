import Spike.Sim
open Aeneas Aeneas.Std Result

/-! The general proof. `vsplit` walks the typed function: each `let` becomes a hypothesis,
and each `if` or `match` becomes one case per path. `crun` then walks Core, one statement at
a time. New rules are added with `macro_rules`, so a type brings its own rules. -/
namespace Core

open Lean Elab Tactic Meta in
elab "clear_todo" : tactic => withMainContext do
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    if (← instantiateMVars d.type).isAppOf ``Core.Todo then
      replaceMainGoal [← (← getMainGoal).clear d.fvarId]
open Lean Elab Tactic Meta in
/-- Refuting a path needs its logic, not the program state, whose values can be very long. -/
elab "clear_state" : tactic => withMainContext do
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOf ``Core.Todo || t.isAppOf ``Core.V || t.isAppOf ``Core.Upd || t.isAppOf ``Core.Base then
      try replaceMainGoal [← (← getMainGoal).clear d.fvarId] catch _ => pure ()
open Lean Elab Tactic Meta in
/-- `tauto` is exponential in the size of the conditions, so it only runs on small ones. -/
elab "small_logic" : tactic => withMainContext do
  let mut n := 0
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    unless t.isAppOf ``Or || t.isAppOf ``And || t.isAppOf ``Not do continue
    n := n + t.sizeWithoutSharing
  if n > 300 then throwError "too large for tauto"
/-- The expression under test is a plain read, so searching it can't branch. -/
elab "is_read" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainTarget
  let goal ← Lean.instantiateMVars goal
  let e := goal.getAppArgs[2]!
  unless (e.getAppFn.isConstOf ``Core.Expr.var || e.getAppFn.isConstOf ``Core.Expr.field) do
    Lean.throwError "not a plain read"
/-- The view has stated the test, so a rule is checking it rather than choosing it. -/
elab "is_stated" : tactic => do
  let goal ← Lean.Elab.Tactic.getMainTarget
  let goal ← Lean.instantiateMVars goal
  if goal.getAppArgs[3]!.getAppFn.isMVar then Lean.throwError "the test isn't stated yet"
syntax "isnone" : tactic
macro_rules | `(tactic| isnone) => `(tactic| first | rfl | assumption | (simp_all; done))
syntax "known" : tactic
macro_rules | `(tactic| known) => `(tactic| first | assumption | trivial | omega | (small_logic; tauto) | (clear_todo; simp_all; done))
syntax "refuted" : tactic
macro_rules | `(tactic| refuted) => `(tactic| first | contradiction | omega | (small_logic; tauto) | (clear_state; simp_all; done) | (clear_todo; simp_all; done) | (simp_all; done) | (simp only [decide_eq_true_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not] at *; first | omega | (small_logic; tauto)))

syntax "vsplit " ident : tactic
macro_rules
  | `(tactic| vsplit $h:ident) => `(tactic| first
    | (revert $h:ident; with_reducible refine Core.ok_intro ?_; intro e; subst e)
    | (revert $h:ident; with_reducible exact Core.fail_intro)
    | ((revert $h:ident; with_reducible refine Core.bind_intro ?_; intro tmp hx hk; vsplit hx) <;> vsplit hk)
    | (revert $h:ident; (with_reducible refine Core.ite_intro ?_ ?_) <;> (intro hc hk; vsplit hk))
    | (split at $h:ident <;> vsplit $h)
    | (rw [Core.unwrap_iff] at $h:ident; try (have e := Option.some.inj $h:ident; subst e))
    | skip)

syntax "sim" : tactic
syntax "sim'" : tactic
syntax "sim0" : tactic
syntax "sim_read" : tactic
syntax "s_hof" : tactic
syntax "s_var" : tactic
syntax "s_lit" : tactic
syntax "s_bin" : tactic
syntax "s_prim" : tactic
syntax "s_field" : tactic
syntax "s_rec" : tactic
syntax "s_call" : tactic
syntax "s_branch" : tactic
syntax "s_misc" : tactic
syntax "s_decided" : tactic
syntax "sim_v" : tactic
syntax "simb" : tactic
syntax "simc" : tactic
syntax "post" : tactic
syntax "siml" : tactic
syntax "simf" : tactic

macro_rules | `(tactic| post) => `(tactic| first | exact Core.post_ret | (apply Core.post_seq; post) | exact Core.post_unit | (apply Core.post_loop; intro v s h1 h2; exact ⟨h1, h2⟩) | (apply Core.post_seqs; intro v s h1 h2; exact ⟨h1, h2⟩))

-- Variables, literals and options. Later rules are tried first.
macro_rules | `(tactic| s_var) => `(tactic| (apply SimE.some_inv; apply SimE.var; assumption))
macro_rules | `(tactic| s_var) => `(tactic| (apply SimE.var; apply V.nil_cast; assumption))
macro_rules | `(tactic| s_var) => `(tactic| (apply SimE.var; assumption))
macro_rules | `(tactic| s_lit) => `(tactic| exact SimE.dnum _)
macro_rules | `(tactic| s_lit) => `(tactic| exact SimE.lit_num ⟨_, by decide, by decide⟩ rfl)
macro_rules | `(tactic| s_lit) => `(tactic| exact SimE.lit_num _ rfl)
macro_rules | `(tactic| s_lit) => `(tactic| exact SimE.lit_big _)
macro_rules | `(tactic| s_lit) => `(tactic| exact SimE.lit_bool _)
macro_rules | `(tactic| s_lit) => `(tactic| exact SimE.lit_str _)
macro_rules | `(tactic| s_lit) => `(tactic| exact SimE.dlit _)
macro_rules | `(tactic| s_lit) => `(tactic| exact SimE.lit_undef (by simp [nothingOk]))
macro_rules | `(tactic| s_lit) => `(tactic| exact SimE.lit_null (by simp [nothingOk]))

-- Arithmetic and strings
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.concat; sim'; sim'))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.badd; sim'; sim'))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.bsub; sim'; sim'))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.bmul; sim'; sim'))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.bdiv; sim'; sim'; assumption))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.brem; sim'; sim'; assumption))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.add; sim'; sim'; assumption))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.sub; sim'; sim'; assumption))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.mul; sim'; sim'; assumption))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.div; sim'; sim'; assumption))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.rem; sim'; sim'; assumption))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.dadd; sim'; sim'; assumption))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.dsub; sim'; sim'; assumption))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.dmul; sim'; sim'; assumption))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.ddiv; sim'; sim'; assumption))
macro_rules | `(tactic| s_bin) => `(tactic| (apply SimE.drem; sim'; sim'; assumption))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.math F64.floor_isInt; sim'))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.math F64.ceil_isInt; sim'))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.math F64.trunc_isInt; sim'))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.floorDiv; sim'; sim'; assumption))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.ceilDiv; sim'; sim'; assumption))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.truncDiv; sim'; sim'; assumption))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.neg; sim'; assumption))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.dmath _; sim'; assumption))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.dneg; sim'; assumption))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.dnumOf; sim'; assumption))
macro_rules | `(tactic| s_misc) => `(tactic| exact SimE.len_lit _ rfl)
macro_rules | `(tactic| s_misc) => `(tactic| exact SimE.len_lit ⟨_, by decide, by decide⟩ rfl)
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.len_str; sim'; assumption))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.len_arr; sim'; assumption))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.dlen_str; sim'; assumption))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.dlen_arr; sim'; assumption))
-- Tried after `at_`, which settles every array whose elements aren't options.
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.at_join; sim'; sim'))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.at_; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimC.startsWith; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimC.endsWith; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimC.strIncludes; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimC.includes_str; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.slice_str; sim'; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.sliceFrom_str; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.slice_arr; sim'; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.sliceFrom_arr; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.strIndexOf; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dstrIndexOf; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dstrLastIndexOf; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dcharCodeAt; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.charAt; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.strLastIndexOf; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.charCodeAt; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.numStr; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.numFinite_opt; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.numFinite; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.numNaN; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.numInteger_opt; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.numInteger; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.numSafe_opt; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.numSafe; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dnumFinite_opt; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dnumFinite; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dnumInteger_opt; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dnumInteger; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dnumSafe_opt; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dnumSafe; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dnumNaN_opt; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dnumNaN; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.toFixed; sim'; sim'; assumption))
-- The result names its arguments, which may be computed, so it is read first.
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.toFixed; rotate_left 2; assumption; all_goals sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.parseIntStr; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.numOfStr; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.boolNum; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.bigOfNum; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.bigOfBig; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.isArray_opt; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.isArray; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.padStart; sim'; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.padEnd; sim'; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (focus (apply SimE.setAdd_; sim'; sim'; (try any_goals infer_instance); (try any_goals infer_instance))))
macro_rules | `(tactic| s_prim) => `(tactic| (focus (apply SimE.setOf_; sim'; (try any_goals infer_instance); (try any_goals infer_instance))))
macro_rules | `(tactic| s_prim) => `(tactic| (focus (apply SimE.setHas_; sim'; sim'; (try any_goals infer_instance); (try any_goals infer_instance))))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.toText_str; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.toText_num; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.toText_bool; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.toText_big; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.show_undef; sim'; exact fun _ => rfl))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.show_null; sim'; exact fun _ => rfl))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.min; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.max; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.abs; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dmin; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.dmax; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.join; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.includes_arr; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.split; sim'; sim'))
macro_rules | `(tactic| s_misc) => `(tactic| exact SimE.nil_str)
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.trim; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.trimStart; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.trimEnd; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.toLower; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.toUpper; sim'; assumption))
-- A null test stored in a variable: the value is the test, so nothing states it first.
syntax "s_nulltest" : tactic
macro_rules | `(tactic| s_nulltest) => `(tactic| (apply SimE.of_c; first
  | (apply SimC.eq_undef; sim'; infer_instance) | (apply SimC.eq_null; sim'; infer_instance)
  | (apply SimC.ne_undef; sim'; infer_instance) | (apply SimC.ne_null; sim'; infer_instance)
  | (apply SimC.isNullish_opt; sim'; infer_instance)))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.of_c; simc))

-- Branching values
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.cond_ite; simb; sim'; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.cond_t; simb; known; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.cond_f; simb; known; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.or_true; sim'; simb; known))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.or_false; simb; known; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.and_true; simb; known; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.and_false; sim'; simb; known))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.coalesce_none; sim'; isnone; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.coalesce_some; sim_v; infer_instance))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.optField_none; sim'; isnone; simp [nothingOk]))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.array; siml))
-- Tried after the plain rule below, which settles every array without `null` or `undefined`.
macro_rules | `(tactic| siml) => `(tactic| (apply siml_cons_some; sim'; siml))
macro_rules | `(tactic| siml) => `(tactic| (apply siml_cons_null; siml))
macro_rules | `(tactic| siml) => `(tactic| (apply siml_cons_undef; siml))
macro_rules | `(tactic| siml) => `(tactic| exact siml_nil)
macro_rules | `(tactic| siml) => `(tactic| (apply siml_cons; sim'; siml))

-- The view split on the left side. Each conclusion only matches its own shape, so these fail fast.
macro_rules | `(tactic| s_decided) => `(tactic| (apply SimE.and_false_c; assumption; simc))
macro_rules | `(tactic| s_decided) => `(tactic| (apply SimE.and_true_c; assumption; simc; simc))
macro_rules | `(tactic| s_decided) => `(tactic| (apply SimE.or_true_c; assumption; simc))
macro_rules | `(tactic| s_decided) => `(tactic| (apply SimE.or_false_c; assumption; simc; simc))

-- Adjusting the type without descending, so these can't call each other forever.
macro_rules | `(tactic| sim') => `(tactic| (apply SimE.of_eq_some; assumption; sim0))
macro_rules | `(tactic| sim') => `(tactic| (apply SimE.unwrap; sim0; assumption))
macro_rules | `(tactic| sim') => `(tactic| (apply SimE.up up_undef; sim0))
macro_rules | `(tactic| sim') => `(tactic| (apply SimE.up up_null; sim0))
macro_rules | `(tactic| sim') => `(tactic| (apply SimE.some; sim0))
macro_rules | `(tactic| sim') => `(tactic| sim0)

-- A value of unknown type that isn't nullish here, so an option is read through.
macro_rules | `(tactic| sim_v) => `(tactic| first | (apply SimE.some_inv; apply SimE.var; assumption) | (apply SimE.unwrap; sim0; first | assumption | rfl) | sim0)

-- A known target may differ from what the code computes only by shape.
-- The expression's head picks the rules to try.
open Lean Elab Tactic Meta in
elab "sim0_go" : tactic => withMainContext do
  let t ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  let e ← whnfR (t.getArg! 2)
  let n := e.getAppFn.constName?.getD .anonymous
  let tac ← match n with
    | ``Expr.var => `(tactic| s_var)
    | ``Expr.lit => `(tactic| s_lit)
    | ``Expr.bin => `(tactic| first | s_bin | s_misc)
    | ``Expr.prim => `(tactic| s_prim)
    | ``Expr.field => `(tactic| s_field)
    | ``Expr.optField => `(tactic| first | s_field | s_misc)
    | ``Expr.record => `(tactic| s_rec)
    | ``Expr.call => `(tactic| s_call)
    | ``Expr.hof => `(tactic| s_hof)
    | ``Expr.reduce => `(tactic| s_hof)
    | ``Expr.or | ``Expr.and | ``Expr.not => `(tactic| first | s_decided | (apply SimE.of_c; simc) | s_branch | s_misc)
    | ``Expr.cond | ``Expr.coalesce => `(tactic| first | s_branch | s_misc)
    | _ => `(tactic| s_misc)
  evalTactic tac
macro_rules | `(tactic| sim0) => `(tactic| sim0_go)

macro_rules | `(tactic| sim) => `(tactic| (apply SimE.conv; sim'; first | rfl | (simp [List.append_assoc]; done) | (simp_all; done)))
macro_rules | `(tactic| sim) => `(tactic| sim')

-- Truth
-- Tried last: when an earlier rule can settle a null test from what is known, it should.
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.ne_of_eq; apply SimC.eq_opts'; sim_read; sim_read; infer_instance; decide))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.ne_of_eq; apply SimC.eq_opt'; sim_read; sim'; infer_instance))
macro_rules | `(tactic| simc) => `(tactic| (is_stated; apply SimC.ne_of_eq; apply SimC.eq_opts; sim'; sim'; infer_instance; decide))
macro_rules | `(tactic| simc) => `(tactic| (is_stated; apply SimC.ne_of_eq; apply SimC.eq_some; sim'; sim'; infer_instance))
macro_rules | `(tactic| simc) => `(tactic| (is_stated; apply SimC.eq_some; sim'; sim'; infer_instance))
macro_rules | `(tactic| simc) => `(tactic| (is_stated; apply SimC.eq_opts; sim'; sim'; infer_instance; decide))
macro_rules | `(tactic| simc) => `(tactic| (is_stated; apply SimC.isNullish_opt; sim'; infer_instance))
macro_rules | `(tactic| simc) => `(tactic| (is_stated; apply SimC.eq_undef; sim'; infer_instance))
macro_rules | `(tactic| simc) => `(tactic| (is_stated; apply SimC.eq_null; sim'; infer_instance))
macro_rules | `(tactic| simc) => `(tactic| (is_stated; apply SimC.ne_undef; sim'; infer_instance))
macro_rules | `(tactic| simc) => `(tactic| (is_stated; apply SimC.ne_null; sim'; infer_instance))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.eq_opt'; sim_read; sim'; infer_instance))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.of_bool; sim_read))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.lt; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.gt; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.le; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.ge; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.eq; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.ne; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.dlt; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.dgt; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.dle; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.dge; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.deq; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.dne; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.eq_str; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.ne_str; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.eq_bool; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.ne_bool; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.lt_big; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.gt_big; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.le_big; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.ge_big; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.eq_big; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.ne_big; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimB.lt_str; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimB.gt_str; sim'; sim'))
macro_rules | `(tactic| simc) => `(tactic| (apply SimB.isNullish_none; sim'; isnone))
macro_rules | `(tactic| simc) => `(tactic| (apply SimB.isNullish_some; sim_v; infer_instance))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.eq_undef_none; sim'; isnone))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.eq_null_none; sim'; isnone))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.ne_undef_none; sim'; isnone))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.ne_null_none; sim'; isnone))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.eq_nothing_some; rfl; sim_v; infer_instance))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.ne_nothing_some; rfl; sim_v; infer_instance))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.not; simb))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.and; simc; simc))
macro_rules | `(tactic| simc) => `(tactic| (apply SimC.or; simc; simc))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.some_inv; apply SimE.var; assumption))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.var; assumption))
macro_rules | `(tactic| sim_read) => `(tactic| exact SimE.lit_bool _)
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimC.startsWith; sim'; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimC.endsWith; sim'; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimC.strIncludes; sim'; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimC.includes_str; sim'; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.includes_arr; sim'; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.numFinite_opt; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.numFinite; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.numNaN; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.numInteger_opt; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.numInteger; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.numSafe_opt; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.numSafe; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.dnumFinite_opt; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.dnumFinite; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.dnumInteger_opt; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.dnumInteger; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.dnumSafe_opt; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.dnumSafe; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.dnumNaN_opt; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.dnumNaN; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.isArray_opt; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.isArray; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (focus (apply SimE.setHas_; sim'; sim'; (try any_goals infer_instance); (try any_goals infer_instance))))

-- Tried last: each of these also accepts a plain value read as a present option.
macro_rules | `(tactic| simb) => `(tactic| (is_read; apply SimB.opt_some; sim'; infer_instance))
macro_rules | `(tactic| simb) => `(tactic| (is_read; apply SimB.opt_big; sim'))
macro_rules | `(tactic| simb) => `(tactic| (is_read; apply SimB.opt_bool; sim'))
macro_rules | `(tactic| simb) => `(tactic| (is_read; apply SimB.opt_num; sim'))
macro_rules | `(tactic| simb) => `(tactic| (is_read; apply SimB.dbl_opt; sim'))
macro_rules | `(tactic| simb) => `(tactic| (is_read; apply SimB.opt_str; sim'))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.none; sim'; isnone))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.obj; sim_v; infer_instance))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.big; sim'))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.num; sim'))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.dbl; sim'))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.str; sim'))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.bool; sim'))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.not; simb))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.and_t; simb; known; simb))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.and_f; simb; known))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.or_f; simb; known; simb))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.or_t; simb; known))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.and_both; simb; simb))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.or_both; simb; simb))
-- The test of a value-level branch, when it is the view's own truth test.
syntax "simb_opt" : tactic
macro_rules | `(tactic| simb_opt) => `(tactic| (is_read; first
  | (apply SimB.opt_str; sim') | (apply SimB.opt_num; sim') | (apply SimB.opt_bool; sim')
  | (apply SimB.opt_big; sim') | (apply SimB.opt_some; sim'; infer_instance)))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.cond_t; simb_opt; known; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.cond_f; simb_opt; known; sim'))
-- With no stated value the type is free, and an assigned chain usually gives a string.
macro_rules | `(tactic| s_branch) => `(tactic| (focus (apply SimE.chain_skip (k' := .undef) (β := List Nat); sim'; isnone; rfl; all_goals infer_instance)))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.chain_skip; sim'; isnone; first | rfl | exact Or.inl rfl))
/-- A test on a present value is in scope. These rules succeed on `apply` for any branch, so
without this they would explore every condition twice. -/
elab "has_present" : tactic => Lean.Elab.Tactic.withMainContext do
  -- Only the head of each fact: a pending step can hold a very long string literal.
  for d in (← Lean.getLCtx) do
    if d.isImplementationDetail || d.type.isAppOf ``Core.Todo then continue
    let ty := (← Lean.instantiateMVars d.type).consumeMData
    let t := (if ty.isAppOf ``Not then ty.appArg! else ty).consumeMData
    unless t.isAppOfArity ``Eq 3 do continue
    let lhs := (t.appFn!.appArg!).consumeMData
    if (lhs.isAppOf ``Js.truthyStr || lhs.isAppOf ``Js.truthyNum) && lhs.appArg!.isAppOf ``Option.some then return
  Lean.throwError "no test on a present value"
-- A tested value already known to be present. `known` must then hold, so these can't misfire.
macro_rules | `(tactic| s_branch) => `(tactic| (has_present; apply SimE.cond_t; apply SimB.present_str; sim'; known; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (has_present; apply SimE.cond_f; apply SimB.present_str; sim'; known; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (has_present; apply SimE.or_false; apply SimB.present_str; sim'; known; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (has_present; apply SimE.or_true; sim'; apply SimB.present_str; sim'; known))
macro_rules | `(tactic| s_branch) => `(tactic| (has_present; apply SimE.cond_t; apply SimB.present_num; sim'; known; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (has_present; apply SimE.cond_f; apply SimB.present_num; sim'; known; sim'))
-- `f(x) || d` where the left side reads as an option: tested with the option's truth, then unwrapped.
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.or_false; (first | (apply SimB.opt_num; sim') | (apply SimB.opt_str; sim')); known; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.or_unwrap_num; sim'; known; known))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.or_unwrap_str; sim'; known; known))
-- `x?.m() ?? d`: the conclusions only match this shape, so these fail fast on anything else.
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.chain_none; sim'; isnone; sim'))
macro_rules | `(tactic| s_branch) => `(tactic| (apply SimE.chain_some; sim'; assumption; infer_instance; sim'; infer_instance))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.ne_opts; sim_read; sim_read; infer_instance; decide))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.ne_opt; sim_read; sim'; infer_instance))
macro_rules | `(tactic| simb) => `(tactic| (apply SimB.of_c; simc))

-- Statements. Core and the typed function advance together: `vdrain` consumes what the next
-- statement needs, and the statement's kind then picks one rule.
syntax "c_nil" : tactic
syntax "c_set" : tactic
syntax "c_expr" : tactic
syntax "c_ret" : tactic
syntax "c_ite" : tactic
syntax "c_ite_lock" : tactic
syntax "c_join" : tactic
syntax "c_seqs" : tactic
syntax "c_wend" : tactic
syntax "c_loop_end" : tactic
syntax "l_conj" : tactic
syntax "c_join1" : tactic
syntax "c_join2" : tactic
syntax "c_for" : tactic
syntax "c_while" : tactic
syntax "c_brk" : tactic
syntax "c_cont" : tactic
syntax "v_split" : tactic
syntax "v_ok" : tactic
syntax "v_leaf" : tactic
syntax "v_fail" : tactic
syntax "v_ite" : tactic
syntax "seq_out" : tactic
syntax "vall" : tactic
syntax "crun" : tactic
open Lean Elab Tactic Meta

/-- The pending typed step: the head of its computation and the binder of what follows. -/
def todoHead : TacticM (Option (Lean.Expr × Option Name)) := withMainContext do
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOf ``Core.Todo do continue
    let m := (ty.getArg! 1).consumeMData
    if m.isAppOf ``Aeneas.Std.bind || m.isAppOf ``Bind.bind then
      let n := m.getAppNumArgs
      let inner := (m.getArg! (n - 2)).consumeMData
      let f := (m.getArg! (n - 1)).consumeMData
      return some (inner, if f.isLambda then some f.bindingName! else some Name.anonymous)
    return some (m, none)
  return none

def revertTodo : TacticM Unit := withMainContext do
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    let ty ← instantiateMVars d.type
    if ty.isAppOf ``Core.Todo then
      let (_, g) ← (← getMainGoal).revert #[d.fvarId]
      replaceMainGoal [g]
      return

def headIs (e : Lean.Expr) (n : Name) : Bool := e.getAppFn.isConstOf n
def isBranch (e : Lean.Expr) : MetaM Bool := do
  return headIs e ``ite || headIs e ``dite || (← Lean.Meta.isMatcherApp e)

/-- Reading `xs[i]!` twice gives two names for one value. This keeps the first. -/
elab "dedup_some" : tactic => withMainContext do
  let decls := (← getLCtx).decls.toList.reverse.filterMap id
  let isSomeEq (t : Lean.Expr) : Bool := t.isAppOfArity ``Eq 3 && (t.getArg! 2).isAppOfArity ``Option.some 2
  let mut newest : Option LocalDecl := none
  for d in decls do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOf ``Core.Todo then continue
    if isSomeEq t then newest := some d
    break
  let some n := newest | return
  let tn ← instantiateMVars n.type
  let r := (tn.getArg! 2).getArg! 1
  unless r.isFVar do return
  for d in decls do
    if d.fvarId == n.fvarId || d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if isSomeEq t && t.getArg! 1 == tn.getArg! 1 then
      let e ← mkEqTrans (← mkEqSymm n.toExpr) d.toExpr
      let pf ← mkAppM ``Core.some_inj #[e]
      let g ← getMainGoal
      let (h, g') ← (← g.assert `heq (← inferType pf) pf).intro1P
      let g'' ← Lean.Meta.subst g' h
      replaceMainGoal [g'']
      return

/-- A constant computed in steps, read as one step. It can't branch, so this keeps one goal. -/
syntax "vchain " ident : tactic
macro_rules
  | `(tactic| vchain $h:ident) => `(tactic| first
    | (revert $h:ident; with_reducible refine Core.ok_intro ?_; intro e; subst e)
    | ((revert $h:ident; with_reducible refine Core.bind_intro ?_; intro tmp hx hk; vchain hx) <;> vchain hk)
    | skip)

/-- A pure step run twice gives two names for one value, and `s.length` read in a test and
again in the next statement would otherwise be unrelated. This keeps the first name. -/
elab "dedup_ok" : tactic => withMainContext do
  let decls := (← getLCtx).decls.toList.reverse.filterMap id
  let isOkEq (t : Lean.Expr) : Bool := t.isAppOfArity ``Eq 3 && (t.getArg! 2).isAppOfArity ``Aeneas.Std.Result.ok 2
  let mut newest : Option LocalDecl := none
  for d in decls do
    if d.isImplementationDetail || d.type.isAppOf ``Core.Todo then continue
    if isOkEq (← instantiateMVars d.type) then newest := some d
    break
  let some n := newest | return
  let tn ← instantiateMVars n.type
  let r := (tn.getArg! 2).getArg! 1
  unless r.isFVar do return
  for d in decls do
    if d.fvarId == n.fvarId || d.isImplementationDetail || d.type.isAppOf ``Core.Todo then continue
    let t ← instantiateMVars d.type
    if isOkEq t && t.getArg! 1 == tn.getArg! 1 then
      let e ← mkEqTrans (← mkEqSymm n.toExpr) d.toExpr
      let pf ← mkAppM ``Core.ok_inj' #[e]
      let g ← getMainGoal
      let (h, g') ← (← g.assert `heq (← inferType pf) pf).intro1P
      let g'' ← Lean.Meta.subst g' h
      replaceMainGoal [g'']
      return

elab "v_step" : tactic => do
  revertTodo
  evalTactic (← `(tactic| with_reducible refine Core.todo_bind ?_))
  evalTactic (← `(tactic| (intro tmp hx hk; first | (revert hx; with_reducible refine Core.ok_intro ?_; intro e; subst e) | (rw [Core.unwrap_iff] at hx; try dedup_some; try (have e := Option.some.inj hx; subst e)) | (vchain hx; try dedup_ok))))

/-- Reduces the pending step when it matches on a known constructor, as after a loop. -/
def todoReduce : TacticM Unit := withMainContext do
  for d in (← getLCtx).decls.toList.reverse do
    let some d := d | continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOf ``Core.Todo do continue
    let m := (ty.getArg! 1).consumeMData
    if m.getAppFn.isConstOf ``Aeneas.Std.uncurry then
      let some u ← unfoldDefinition? m | return
      let m' ← whnfCore u
      let g ← (← getMainGoal).replaceLocalDeclDefEq d.fvarId (mkAppN ty.getAppFn #[ty.getArg! 0, m', ty.getArg! 2])
      replaceMainGoal [g]
    return

/-- Consumes pure steps up to the end of one source statement. -/
partial def vdrain : TacticM Unit := do
  todoReduce
  let some (m, binder) ← todoHead | return
  if headIs m ``Aeneas.Std.Result.fail then evalTactic (← `(tactic| v_fail)); return
  if binder.isNone then
    if headIs m ``Aeneas.Std.Result.ok then evalTactic (← `(tactic| v_ok))
    return
  if (← isBranch m) || headIs m ``Aeneas.Std.loop then return
  evalTactic (← `(tactic| v_leaf))
  if headIs m ``Aeneas.Std.Result.ok then
    if let some b := binder then
      unless b.toString.startsWith "tmp" || b.isInternal || b.isAnonymous do return
  if (← getGoals).isEmpty then return
  vdrain

elab "vall_go" : tactic => do
  for _ in [0:200] do
    let some (m, binder) ← todoHead | return
    if binder.isNone || (← isBranch m) || headIs m ``Aeneas.Std.loop then return
    evalTactic (← `(tactic| v_leaf))

syntax "c_split" : tactic
syntax "b_set" : tactic
syntax "b_expr" : tactic
syntax "b_ite" : tactic
syntax "b_lock" : tactic
syntax "b_join" : tactic

/-- Runs `a`, keeping nothing if it fails. -/
def attempt (a : TSyntax `tactic) : TacticM Bool := do
  let saved ← Tactic.saveState
  try
    Tactic.withoutRecover (evalTactic a)
    pure true
  catch e =>
    if (← IO.getEnv "BRIDGE_TRACE").isSome then
      IO.eprintln s!"ATTEMPT FAILED {← e.toMessageData.toString}"
    saved.restore
    pure false

/-- Each statement has a first part that can be retried and a rest that can't, so a failure
late in a function doesn't re-explore everything before it. -/
elab "crun_go" : tactic => withMainContext do
  vdrain
  if (← getGoals).isEmpty then return
  -- A final `ok` can always be taken now.
  if let some (m, none) ← todoHead then
    if headIs m ``Aeneas.Std.Result.ok then evalTactic (← `(tactic| v_ok))
  withMainContext do
  let t ← whnfR (← instantiateMVars (← (← getMainGoal).getType))
  unless t.isAppOf ``Core.Wp do throwError "STUCK, not a Core goal"
  let cs ← whnfD (t.getArg! 2)
  let kind ← if cs.isAppOf ``List.nil then pure `nil else do
    let c ← whnfD (cs.getArg! 1)
    pure c.getAppFn.constName!
  -- Marks progress on stderr; the bridge reports the last one seen when a check gets stuck
  -- or times out, so the report names the construct instead of a bare STUCK.
  IO.eprintln s!"PROOFCI_STEP {kind} {(toString (← ppExpr cs)).take 120}"
  let pending ← todoHead
  let branch ← match pending with
    | some (m, _) => isBranch m
    | none => pure false
  let tail := match pending with
    | some (_, b) => b.isNone
    | none => false
  let split ← `(tactic| c_split)
  -- A conditional expression over a pending branch needs that branch's case, so split now.
  if branch && (kind == ``Stmt.ret || kind == ``Stmt.set) then
    let c ← whnfD (cs.getArg! 1)
    let e ← whnfR (c.getArg! (if kind == ``Stmt.ret then 0 else 1))
    -- `(c ? a : b) || d` computes its left side first, so the pending branch is that one.
    let left ← if e.isAppOf ``Expr.or || e.isAppOf ``Expr.and then whnfR (e.getArg! 0) else pure e
    if e.isAppOf ``Expr.cond || left.isAppOf ``Expr.cond then
      evalTactic split
      return
  match kind with
  | `nil =>
    if (t.getArg! 3).isAppOf ``Core.Seq then evalTactic (← `(tactic| c_nil))
    else if (t.getArg! 3).isAppOf ``Core.SeqS then evalTactic (← `(tactic| c_seqs))
    else if (t.getArg! 3).isAppOf ``Core.WEnd' then evalTactic (← `(tactic| c_wend))
    else if branch then evalTactic split
    else if (t.getArg! 3).isAppOf ``Core.LoopQ then evalTactic (← `(tactic| c_loop_end))
    else if (t.getArg! 3).isAppOf ``Core.RetU then evalTactic (← `(tactic| (exact Core.wp_nil ⟨Or.inl rfl, by assumption⟩)))
    else evalTactic (← `(tactic| c_nil))
  | ``Stmt.forOf => evalTactic (← `(tactic| c_for))
  | ``Stmt.whileL => evalTactic (← `(tactic| c_while))
  | ``Stmt.brk => evalTactic (← `(tactic| c_brk))
  | ``Stmt.cont => evalTactic (← `(tactic| c_cont))
  | ``Stmt.throw =>
    if branch then evalTactic split else throwError "STUCK on a throw the typed function doesn't take"
  | ``Stmt.set | ``Stmt.expr | ``Stmt.ret | ``Stmt.ite =>
    if kind == ``Stmt.ite && branch && !tail then
      if ← attempt (← `(tactic| c_join)) then
        evalTactic (← `(tactic| b_join))
        return
    let (first_, rest) ← match kind with
      | ``Stmt.set => pure (← `(tactic| (apply step_set; first | sim | s_nulltest)), ← `(tactic| b_set))
      | ``Stmt.expr => pure (← `(tactic| (apply step_expr; sim)), ← `(tactic| b_expr))
      | ``Stmt.ret => pure (← `(tactic| (apply step_ret; post; assumption; sim)), ← `(tactic| skip))
      | _ =>
        let lock := match pending with
          | some (m, _) => tail && headIs m ``ite
          | none => false
        pure (← `(tactic| (apply step_ite; simb)), ← if lock then `(tactic| b_lock) else `(tactic| b_ite))
    if ← attempt first_ then evalTactic rest; return
    if !tail then
      evalTactic (← `(tactic| vall))
      if ← attempt first_ then evalTactic rest; return
    -- `let x;` has no value in the typed function, so nothing is left to pair with it.
    if kind == ``Stmt.set then
      if ← attempt (← `(tactic| (apply step_dead))) then evalTactic (← `(tactic| b_expr)); return
    if (← todoHead).isSome then
      if let some (m, _) ← todoHead then
        if ← isBranch m then evalTactic split; return
    let report ← match kind with
      | ``Stmt.set => `(tactic| (apply step_set; first | sim | fail "STUCK at an assignment: no step matched its right side"))
      | ``Stmt.expr => `(tactic| (apply step_expr; first | sim | fail "STUCK at a statement: no step matched this expression"))
      | ``Stmt.ret => `(tactic| (apply step_ret; post; assumption; first | sim | fail "STUCK at the return: the returned value did not match"))
      | _ => `(tactic| (apply step_ite; first | simb | fail "STUCK at a conditional: no step matched its test"))
    evalTactic report
    throwError "STUCK: the tactics could not step this {kind}"
  | n => throwError "STUCK on statement {n}"

macro_rules | `(tactic| crun) => `(tactic| crun_go)
macro_rules | `(tactic| vall) => `(tactic| vall_go)

macro_rules | `(tactic| v_leaf) => `(tactic| v_step)
elab "v_ok_go" : tactic => do
  revertTodo
  evalTactic (← `(tactic| with_reducible refine Core.todo_ok ?_))
  evalTactic (← `(tactic| intro e; subst e))
elab "v_fail_go" : tactic => do
  revertTodo
  evalTactic (← `(tactic| with_reducible exact Core.todo_fail))
macro_rules | `(tactic| v_ok) => `(tactic| v_ok_go)
macro_rules | `(tactic| v_fail) => `(tactic| v_fail_go)
elab "v_ite_go" : tactic => do
  revertTodo
  evalTactic (← `(tactic| (with_reducible refine Core.todo_ite ?_ ?_) <;> intro hc hk))
elab "v_decide_go" : tactic => do
  revertTodo
  let settled ← attempt (← `(tactic| ((with_reducible refine Core.todo_pos ?_ ?_); assumption)))
  let settled ← if settled then pure true else attempt (← `(tactic| ((with_reducible refine Core.todo_neg ?_ ?_); assumption)))
  let settled ← if settled then pure true else attempt (← `(tactic| ((with_reducible refine Core.todo_pos ?_ ?_); known)))
  let settled ← if settled then pure true else attempt (← `(tactic| ((with_reducible refine Core.todo_neg ?_ ?_); known)))
  if settled then evalTactic (← `(tactic| (intro hk; crun)))
  else evalTactic (← `(tactic| ((with_reducible refine Core.todo_ite ?_ ?_) <;> (intro hc hk; first | (exfalso; refuted) | crun))))
elab "v_split_go" : tactic => do
  revertTodo
  let some (_, _) := some (0, 0) | return
  evalTactic (← `(tactic| first
    | (with_reducible refine Core.todo_bind ?_; intro tmp hx hk; vsplit hx)
    | ((with_reducible refine Core.todo_ite ?_ ?_) <;> intro hc hk)
    | (intro hz; unfold Todo at hz; split at hz <;> (have hk : Todo _ _ := hz; clear hz))))
macro_rules | `(tactic| v_split) => `(tactic| v_split_go)
macro_rules | `(tactic| seq_out) => `(tactic| first | (apply seq_exit; simp; seq_out) | skip)

macro_rules | `(tactic| c_nil) => `(tactic| (apply step_nil; crun))
macro_rules | `(tactic| c_split) => `(tactic| (focus (v_split; all_goals (first | (exfalso; refuted) | crun))))
macro_rules | `(tactic| b_set) => `(tactic| (intro s' hv hk; carry hk; clear hk; crun))
macro_rules | `(tactic| b_expr) => `(tactic| (intro s' hk; carry hk; clear hk; crun))
macro_rules | `(tactic| b_ite) => `(tactic| (
  (focus (intro hp s' hk; first | (exfalso; refuted) | (carry hk; clear hk; crun)))
  (focus (intro hp s' hk; first | (exfalso; refuted) | (carry hk; clear hk; crun)))))
macro_rules | `(tactic| b_lock) => `(tactic| (
  (focus (intro hp s' hk; first | (exfalso; contradiction) | (carry hk; clear hk; v_decide_go)))
  (focus (intro hp s' hk; first | (exfalso; contradiction) | (carry hk; clear hk; v_decide_go)))))
macro_rules | `(tactic| l_conj) => `(tactic| repeat' (first | trivial | assumption | (apply V.nil_cast; assumption) | apply And.intro))
macro_rules | `(tactic| c_loop_end) => `(tactic| (apply wp_nil; (first | refine ⟨(), rfl, Or.inl rfl, ?_, ?_⟩ | refine ⟨_, rfl, Or.inl rfl, ?_, ?_⟩); assumption; l_conj))
macro_rules | `(tactic| c_brk) => `(tactic| (apply step_brk; seq_out; refine Or.inl ⟨rfl, ?_, ?_⟩; assumption; l_conj))
macro_rules | `(tactic| c_cont) => `(tactic| (apply step_cont; seq_out; first | (show Wp _ _ _ _; crun) | ((first | refine ⟨(), rfl, Or.inr rfl, ?_, ?_⟩ | refine ⟨_, rfl, Or.inr rfl, ?_, ?_⟩); assumption; l_conj)))
macro_rules | `(tactic| c_seqs) => `(tactic| (apply wp_nil; show Wp _ _ _ _; crun))
macro_rules | `(tactic| c_wend) => `(tactic| (apply wp_nil; refine ⟨rfl, _, rfl, Or.inl rfl, ?_, ?_⟩; assumption; l_conj))
elab "v_keep" : tactic => do
  revertTodo
  evalTactic (← `(tactic| with_reducible refine Core.todo_bind ?_))
syntax "j_side" : tactic
macro_rules | `(tactic| c_join1) => `(tactic| (
  v_keep; intro tj hj hk
  apply step_join1 (tj := tj)
  simb
  (focus (intro hp s' he; carry he; clear he; have hj' := Core.ite_pos_of hp hj; vsplit hj'; all_goals sim))
  (focus (intro hp; have hj' := Core.ite_neg_of hp hj; vsplit hj'; all_goals assumption))))
macro_rules | `(tactic| c_join2) => `(tactic| (
  v_keep; intro tj hj hk
  apply step_join (tj := tj)
  simb
  (focus (intro hp s' he; carry he; clear he; have hj' := Core.ite_pos_of hp hj; vsplit hj'; all_goals sim))
  (focus (intro hp s' he; carry he; clear he; have hj' := Core.ite_neg_of hp hj; vsplit hj'; all_goals sim))))
macro_rules | `(tactic| c_join) => `(tactic| first | c_join1 | c_join2)
macro_rules | `(tactic| b_join) => `(tactic| (intro s' hv hu; carry hu; clear hu; crun))

syntax "prog_lookup" : tactic
macro_rules | `(tactic| prog_lookup) => `(tactic| fail "no such function")
macro_rules | `(tactic| s_hof) => `(tactic| fail "no callback rule")
syntax "c_cb" : tactic
open Lean Elab Tactic Meta in
/-- Solves instances the goal is still waiting on. Under a rule like `SimE.setOf_` the element
type is only known once the callback's result is, and an open instance blocks `clear`. -/
elab "fill_insts" : tactic => withMainContext do
  for m in ← getMVars (← instantiateMVars (← getMainTarget)) do
    let type ← instantiateMVars (← m.getType)
    if (← isClass? type).isSome then
      try m.assign (← synthInstance type) catch _ => pure ()
open Lean Elab Tactic in
elab "c_cb_t" : tactic => do
  evalTactic (← `(tactic| fill_insts))
  unless ← attempt (← `(tactic| c_cb)) do throwError "STUCK in a callback"
macro_rules | `(tactic| c_cb) => `(tactic| (
  unfold Cb; intro s1 he w a r hw hf
  clear_todo
  carry he; clear he
  apply enter; intro s2 hu he2 hh
  have hv := V.mk' he2 hh hw
  have hb0 := base_of hh
  carry hu; clear hu he2 hh
  beta_reduce at hf
  have hk : Todo _ _ := hf
  clear hf
  crun))
macro_rules | `(tactic| s_hof) => `(tactic| (focus (apply SimE.map_; assumption; sim'; (try any_goals infer_instance); prog_lookup; rfl; c_cb_t)))
macro_rules | `(tactic| s_hof) => `(tactic| (focus (apply SimE.filter_; assumption; sim'; (try any_goals infer_instance); prog_lookup; rfl; c_cb_t)))
macro_rules | `(tactic| s_hof) => `(tactic| (focus (apply SimE.map; sim'; assumption; (try any_goals infer_instance); prog_lookup; rfl; c_cb_t)))
macro_rules | `(tactic| s_hof) => `(tactic| (focus (apply SimE.filter; sim'; assumption; (try any_goals infer_instance); prog_lookup; rfl; c_cb_t)))
macro_rules | `(tactic| s_hof) => `(tactic| (focus (apply SimE.some_; sim'; assumption; (try any_goals infer_instance); prog_lookup; rfl; c_cb_t)))
macro_rules | `(tactic| s_hof) => `(tactic| (focus (apply SimE.every; sim'; assumption; (try any_goals infer_instance); prog_lookup; rfl; c_cb_t)))
macro_rules | `(tactic| s_hof) => `(tactic| (focus (apply SimE.find; sim'; assumption; (try any_goals infer_instance); prog_lookup; rfl; c_cb_t)))
-- `filter` with a type guard: the kept values are stated, and then which nothing they allow.
syntax "s_unwrap_all" : tactic
macro_rules | `(tactic| s_unwrap_all) => `(tactic| (focus (apply SimE.unwrapAll_ (k := .both); assumption; sim'; (try any_goals infer_instance))))
macro_rules | `(tactic| s_unwrap_all) => `(tactic| (focus (apply SimE.unwrapAll_ (k := .null); assumption; sim'; (try any_goals infer_instance))))
macro_rules | `(tactic| s_unwrap_all) => `(tactic| (focus (apply SimE.unwrapAll_ (k := .undef); assumption; sim'; (try any_goals infer_instance))))
macro_rules | `(tactic| s_hof) => `(tactic| s_unwrap_all)
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.append; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.concat_arr; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.replace; sim'; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.replaceAll; sim'; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.reTest; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.reReplace; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.reSplit; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.substring; sim'; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.indexOfStr; sim'; sim'; assumption))
macro_rules | `(tactic| s_misc) => `(tactic| (apply SimE.at_str; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.lastIndexOfStr; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.strRepeat; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.flat; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.atRel_str; sim'; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.atRel; sim'; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.atRel_str; sim'; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.atRel; sim'; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.flat; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.recGet; sim'; sim'; assumption))
macro_rules | `(tactic| sim_v) => `(tactic| (apply SimE.recGet_some; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.recHas; sim'; sim'; assumption))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.recKeys; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.recValues; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.recCopy; sim'))
macro_rules | `(tactic| s_prim) => `(tactic| (apply SimE.recPut; sim'; sim'; sim'; assumption))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.recKeys; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.recValues; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.recCopy; sim'))
macro_rules | `(tactic| s_hof) => `(tactic| (focus (apply SimE.findIndex; sim'; assumption; (try any_goals infer_instance); prog_lookup; rfl; c_cb_t)))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.at_str; sim'; sim'))
macro_rules | `(tactic| sim_read) => `(tactic| (apply SimE.at_; sim'; sim'))
syntax "c_cb2" : tactic
open Lean Elab Tactic in
elab "c_cb2_t" : tactic => do
  unless ← attempt (← `(tactic| c_cb2)) do throwError "STUCK in a callback"
macro_rules | `(tactic| c_cb2) => `(tactic| (
  unfold Cb2; intro s1 he u w b a r hu hw hf
  clear_todo
  carry he; clear he
  apply enter2 (by decide); intro s2 s3 hu2 hu3 he2 he3 hh
  have hv1 := V.mk' he2 hh hu
  have hv2 := V.mk' he3 hh hw
  have hb0 := base_of hh
  carry hu2; carry hu3; clear hu2 hu3 he2 he3 hh
  beta_reduce at hf
  have hk : Todo _ _ := hf
  clear hf
  crun))
macro_rules | `(tactic| s_hof) => `(tactic| (focus (apply SimE.reduce; sim'; sim'; assumption; (try any_goals infer_instance); prog_lookup; rfl; c_cb2_t)))

end Core
