// Two independent counters in a spine of global identity calls.
// --emit generates finite checks using only the upstream checker.
import assert from 'node:assert/strict'

function run(calls, depth, rounds) {
  // A beta redex at the head consumes one unit of core depth.
  // Delta ends the round, leaving beta for the next call to the core.
  let beta = false
  for (let step = 0; step < rounds; step++) {
    let budget = depth
    if (beta) {
      if (!budget) return 0
      --budget
      beta = false
    }
    if (!calls) return 1
    if (!budget) return 0
    --calls
    beta = true
  }
  return 0
}

const emit = process.argv.includes('--emit')
if (emit) console.log(`From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
Import ListNotations.
Definition bot := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition dbl a := EPi NameAnon BDefault a a.
Definition ident a := ELam NameAnon BDefault a (EBVar 0).
Definition n := NameNum NameAnon 97%N.
Definition m := NameNum NameAnon 98%N.
Definition ty := dbl bot.
Definition env := [Build_declaration n [] (dbl ty)
  (Some (ident ty)) DDefinition HintAbbrev].
Fixpoint spine d := match d with
  | 0 => ident bot
  | S i => EApp (EConst n []) (spine i)
  end.
Definition readback (r:result expr) := match r with
  | Accept x => if expr_eqb x (ident bot) then 1 else 2
  | Decline OutOfFuel => 0
  | _ => 3 end.
Definition test mode d f r := readback (run_whnf_rounds r
  (whnf_round_step (checker_mode mode f env []) f env [] empty_context)
  (spine d)).
Definition sample mode d :=
  flat_map (fun f=>map (test mode d f) (seq 0 (d+3))) (seq 0 4).
Definition admit_chain d :=
  admit 2 env (InputDefinition HintAbbrev m [] ty (spine d) InputSafe).
Definition target d := Build_declaration m [] ty (Some (spine d)) DDefinition HintAbbrev.
`)
let readings = 0
for (const d of [0, 1, 2, 3, 4, 7, 12, 19]) {
  const row = []
  for (let f = 0; f < 4; f++) {
    for (let r = 0; r < d + 3; r++) {
      const signal = run(d, f, r)
      assert.equal(signal, Number(f >= Math.min(d, 2) && r > d))
      row.push(signal)
    }
  }
  for (const mode of ['NormalReduction','EagerReduction']) {
    readings += row.length
    if (emit) console.log('Example test_' + mode + d + ' : sample ' + mode + ' ' +
      d + ' = [' + row.join(';') + ']. Proof. vm_compute. reflexivity. Qed.')
  }
  if (emit) console.log('Example install_' + d + ' : admit_chain ' + d +
    ' = Accept (target ' + d + ' :: env). Proof. vm_compute. reflexivity. Qed.')
}
let large = 0
for (const limit of [100000,1000000]) {
  for (let d = limit - 1; d <= limit + 1; d++) {
    for (const depth of [1,2,9]) {
      assert.equal(run(d, depth, limit), Number(depth >= 2 && d < limit))
      ++large
    }
  }
}
if (!emit) console.log({readings, admittedExamples: 8, largeSimulations: large})
