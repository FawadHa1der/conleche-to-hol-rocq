// A table is listed in admission order (oldest first). Each word lists
// the outermost call first. Numeric references stay fixed across insertions.
import assert from 'node:assert/strict'

const span = n => Array.from({ length: n }, (_, i) => i)
const shortWords = n => [[], ...span(n).flatMap(i => [[i], ...span(n).map(j => [i, j])])]

function predict(rows, word) {
  const scores = []
  function total(w) {
    return w.reduce((s, i) => {
      if (!Number.isInteger(i) || i < 0 || i >= scores.length) throw new RangeError('not installed')
      return s + scores[i]
    }, 0)
  }
  for (const row of rows) scores.push(1 + total(row))
  const delta = total(word)
  return { delta, depth: Math.min(3, delta + 1) }
}

// Expand actual calls one at a time. The pending lambda consumes a depth
// unit at the start of the next round. Finishing a call needs a head
// lookup, but the final identity or unvalued variable only needs one unit.
function execute(rows, word, fuel, cap) {
  const todo = word.toReversed()
  let previous = false
  for (let r = 1; r <= cap; ++r) {
    const left = fuel - Number(previous)
    if (left < 1) return null
    if (todo.length === 0) return r
    if (left < 2) return null
    const body = rows[todo.pop()]
    for (let j = body.length - 1; j >= 0; --j) todo.push(body[j])
    previous = true
  }
  return null
}

function *tables(n, rows = []) {
  if (rows.length === n) yield rows
  else for (const row of shortWords(rows.length)) yield *tables(n, [...rows, row])
}
const mixed = [[], [0, 0], [0, 1, 0], [2, 0, 1], [], [3, 4, 2, 1, 0]]
const blocked = 'Decline OutOfFuel'
function test() {
  let graphs = 0, inputs = 0, comparisons = 0
  for (const n of span(6)) {
    const queries = shortWords(n)
    for (const rows of tables(n)) {
      ++graphs
      for (const query of queries) {
        ++inputs
        const { delta, depth } = predict(rows, query)
        for (let f = 0; f <= 4; ++f)
          for (let cap = delta; cap <= delta + 2; ++cap) {
            const expected = f >= depth && cap > delta ? delta + 1 : null
            assert.equal(execute(rows, query, f, cap), expected)
            ++comparisons
          }
      }
    }
  }
  // Equal edge count, equal length and equal longest path do not fix cost.
  const left = [[], [0], [0, 1]]
  const right = [[], [0], [1, 1]]
  assert.equal(predict(left, [2]).delta, 4)
  assert.equal(predict(right, [2]).delta, 5)
  for (const rows of [[[0]], [[1], []], [[], [0, 1]], [[-1]]])
    assert.throws(() => predict(rows, [0]), RangeError)
  assert.throws(() => predict(mixed, [mixed.length]), RangeError)
  const nine = [0, 2, 3, 3, 4, 4, 4, 4, 4].map((d, i) => Array(d).fill(i - 1))
  const top = [8, 8, 8, 8]
  assert.deepEqual(predict(nine, top), { delta: 128340, depth: 3 })
  assert.equal(execute(nine, top, 3, 100000), null)
  assert.equal(execute(nine, top, 3, 1000000), 128341)
  console.log({ graphs, inputs, comparisons })
}

// A bottom leaf costs three nodes in the core alpha test. Each Pi costs
// one plus its children. A failed 256-node shortcut restarts at both
// subtrees at predecessor fuel. The following model is for self-comparison.
function arr(a, b) {
  const nodes = 1 + a.nodes + b.nodes
  return { nodes, bill: nodes <= 256 ? 1 : 1 + Math.max(a.bill, b.bill) }
}
const leaf = { nodes: 3, bill: 1 }
function annotation(n) {
  let b = leaf
  for (let i = 0; i < n; ++i) b = i % 2 ? arr(b, leaf) : arr(leaf, b)
  return arr(b, b)
}

const header = `From Stdlib Require Import List NArith.
From LeanPort Require Import Syntax Checker Declarations WhnfPolicy EagerPolicy.
Import ListNotations.

Definition B := EPi NameAnon BDefault (ESort LZero) (EBVar 0).
Definition arr a b := EPi NameAnon BDefault a b.
Fixpoint tree n :=
  match n with
  | 0=>B
  | S j=>if Nat.even j then arr B (tree j) else arr (tree j) B
  end.
Definition identity b := ELam NameAnon BDefault b (EBVar 0).
Definition key n := NameNum NameAnon (N.of_nat n).
Definition call i t := EApp (EConst (key i) []) t.
Fixpoint word (w:list nat) t :=
  match w with []=>t | i::xs=>call i (word xs t) end.
Definition req a j body :=
  InputDefinition HintOpaque (key j) [] (arr a a)
    (ELam NameAnon BDefault a body) InputSafe.
Definition requests a (gs:list (list nat)) :=
  map (fun p=>req a (fst p) (word (snd p) (EBVar 0))) (combine (seq 0 (length gs)) gs).
Definition install a gs f := check_declarations f [] (requests a gs).
Definition table a gs f := match install a gs f with Accept ds=>ds | _=>[] end.
Definition variable a := push_binding empty_context a None.

Definition sample env g t d :=
  map (fun f=>whnf f env [] g t) (seq 0 5) ++
  map (fun f=>whnf_method (checker_mode EagerReduction f env []) g t) (seq 0 5) ++
  map (fun m=>whnf_loop m (checker_mode NormalReduction 4 env []) 4 env [] g t) [d;S d].`

const list = xs => '[' + xs.map(x => Array.isArray(x) ? list(x) : x).join(';') + ']'
const names = []
function prove(name, goal) {
  assert(!names.includes(name))
  names.push(name)
  console.log(`Example ${name} : ${goal}.\nProof. vm_compute. reflexivity. Qed.`)
}
function samples(label, env, ctx, term, result, delta, depth) {
  const at = span(5).map(f => f < depth ? blocked : 'Accept ' + result)
  prove(label, `sample ${env} ${ctx} ${term} ${delta}=\n  ${list([...at, ...at, blocked, 'Accept ' + result])}`)
}

function emit() {
  console.log(header)
  const groups = [
    [0, [[]], [[], [0], [0, 0]]],
    [0, mixed, [[], [0], [1], [2], [3], [4], [5], [0, 5], [5, 0], [5, 3, 5]]],
    [2, [[], [0], [0, 1]], [[2]]],
    [2, [[], [0], [1, 1]], [[2]]],
    [31, [[], [0, 0], [1, 0]], [[2], [0, 2], []]],
    [32, [[], [0, 0], [1, 0]], [[2], [0, 2], []]],
    [64, [[], [0, 0], [1, 0]], [[2], []]],
    [66, [[], [0, 0], [1, 0]], [[2], []]]
  ]
  for (const [i, [n, rows, queries]] of groups.entries()) {
    const a = annotation(n)
    const admit = Math.max(2, arr(a, a).bill)
    console.log(`
Definition t${i} := tree ${n}.
Definition a${i} := arr t${i} t${i}.
Definition rows${i} : list (list nat) := ${list(rows)}.
Definition e${i} := table a${i} rows${i} ${admit}.`)
    prove('accept_' + i, `length e${i}=${rows.length}`)
    prove('starve_' + i, `install a${i} rows${i} ${admit - 1}=${blocked}`)
    for (const [k, query] of queries.entries()) {
      const { delta, depth } = predict(rows, query)
      const price = Math.max(2, a.bill + Number(query.length > 0))
      for (const open of [true, false]) {
        const label = (open ? 'open_' : 'closed_') + i + '_' + k
        const ctx = open ? `(variable a${i})` : 'empty_context'
        const end = open ? '(EBVar 0)' : `(identity t${i})`
        const program = `(word ${list(query)} ${end})`
        samples(label, 'e' + i, ctx, program, end, delta, depth)
        prove('type_' + label, `map (fun f=>check f e${i} [] ${ctx} ${program} a${i}) [${price - 1};${price}]=
  [Decline OutOfFuel;Accept tt]`)
      }
    }
  }
  // Same bound index, same shape, but now the slot has a stored value.
  // An extra lookup consumes depth before its value can reach a call.
  console.log(`
Definition local_value := call 1 (identity B).
Definition valued := push_binding empty_context a1 (Some local_value).`)
  prove('value_typed', 'check 2 e1 [] empty_context local_value a1=Accept tt')
  prove('use_typed', 'check 2 e1 [] valued (call 0 (EBVar 0)) a1=Accept tt')
  samples('use_valued', 'e1', 'valued', '(call 0 (EBVar 0))', '(identity B)', 4, 4)
  samples('use_unvalued', 'e1', '(variable a1)', '(call 0 (EBVar 0))', '(EBVar 0)', 1, 2)

  // A scoped call outside a lambda still needs an actual binding.
  prove('loose', 'whnf 3 e1 [] empty_context (call 0 (EBVar 0))=Reject LooseBoundVariable')
  prove('missing', 'whnf 3 e1 [] empty_context (call 6 (identity B))=Reject UnknownConstant')
  prove('self', 'install a1 [[0]] 8=Reject UnknownConstant')
  prove('forward', 'install a1 [[1];[]] 8=Reject UnknownConstant')
  prove('nested_missing', 'install a1 [[];[0;1]] 8=Reject UnknownConstant')
  prove('duplicate', 'check_declarations 8 e1 [req a1 1 (EBVar 0)]=Reject DuplicateDeclaration')
  prove('bad_index', 'check_declarations 8 e1 [req a1 6 (EBVar 1)]=Reject MalformedDeclaration')
  prove('wrong_type', 'check_declarations 32 e1 [req B 6 (call 1 (EBVar 0))]=Reject TypeMismatch')
  prove('low_type', 'check_declarations 2 e1 [req B 6 (call 1 (EBVar 0))]=Decline OutOfFuel')
  prove('wrong_input', 'check 32 e1 [] empty_context (call 1 (identity a1)) a1=Reject TypeMismatch')
  prove('low_input', 'check 2 e1 [] empty_context (call 1 (identity a1)) a1=Decline OutOfFuel')
  prove('raw_input', 'whnf 3 e1 [] empty_context (call 1 (identity a1))=Accept (identity a1)')
  console.log()
  for (const name of names) console.log('Print Assumptions ' + name + '.')
}
if (process.argv[2] === '--check') test()
else if (process.argv[2] === '--emit') emit()
else throw new Error('use --check or --emit')
