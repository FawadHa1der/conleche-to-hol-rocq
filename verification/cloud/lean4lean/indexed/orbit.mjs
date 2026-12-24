// node orbit.mjs [--check]
// Finite experiment on the numerical transfer u -> v[u]. No prover inputs.
// Count ordered syntax trees, so swapping max's children counts separately.
import assert from 'node:assert/strict'

const size = 11
const cap = 16
const check = process.argv.includes('--check')
assert.equal(process.argv.length, check ? 3 : 2, 'usage: node orbit.mjs [--check]')

// Direct evaluation never reads the structural classification.
function evaluate(e, u) {
  switch (e.op) {
    case 'zero': return 0
    case 'u': return u
    case 'succ': return 1 + evaluate(e.x, u)
    case 'max': return Math.max(evaluate(e.x, u), evaluate(e.y, u))
    case 'imax': {
      const right = evaluate(e.y, u)
      return right === 0 ? 0 : Math.max(evaluate(e.x, u), right)
    }
  }
}

// An eventual value is a constant c, or u+c when growing is true.
function classify(e) {
  if (e.op === 'zero') return { growing: false, c: 0 }
  if (e.op === 'u') return { growing: true, c: 0 }
  const a = classify(e.x)
  if (e.op === 'succ') return { growing: a.growing, c: a.c + 1 }
  const b = classify(e.y)
  if (e.op === 'imax' && !b.growing && b.c === 0) return b
  if (a.growing !== b.growing) return a.growing ? a : b
  return a.c >= b.c ? a : b
}

function show(e) {
  if (!e.x) return e.op === 'zero' ? '0' : 'u'
  if (!e.y) return 'succ(' + show(e.x) + ')'
  return e.op + '(' + show(e.x) + ', ' + show(e.y) + ')'
}

function* trees() {
  const bySize = [[], [{ op: 'zero', hasU: false }, { op: 'u', hasU: true }]]
  for (const e of bySize[1]) yield [1, e]
  for (let n = 2; n <= size; n++) {
    const row = []
    for (const x of bySize[n - 1]) {
      const e = { op: 'succ', x, hasU: x.hasU }
      if (n < size) row.push(e)
      yield [n, e]
    }
    for (let i = 1; i < n - 1; i++) {
      for (const x of bySize[i]) for (const y of bySize[n - i - 1]) {
        for (const op of ['max', 'imax']) {
          const e = { op, x, y, hasU: x.hasU || y.hasU }
          if (n < size) row.push(e)
          yield [n, e]
        }
      }
    }
    bySize.push(row)
  }
}

// Saturate a finite system from rank zero. Each newly attained input is
// used once for every rule, adding the output and all smaller ranks.
// Clipping at the top models the question "is rank k attained?" for
// k up to that bound. Reaching the top alone cannot decide divergence.
function closure(tables) {
  const top = tables[0].length - 1
  const reached = new Set([0])
  for (const n of reached) {
    for (const f of tables) {
      const m = Math.min(f[n], top)
      for (let k = 0; k <= m; k++) reached.add(k)
    }
  }
  return reached.size - 1
}

// Independently find the smallest invariant prefix containing zero.
function invariant(tables) {
  const top = tables[0].length - 1
  for (let k = 0; k < top; k++) {
    if (tables.every(f => f.slice(0, k + 1).every(m => m <= k))) return k
  }
  return top
}

const counts = {
  trees: 0, fixedAtZero: 0, positiveOneStep: 0, positiveTwoSteps: 0,
  unbounded: 0, largestFinite: 0
}
const errors = {
  containsUImpliesGrowing: 0, growingImpliesUnboundedOrbit: 0,
  positiveStartImpliesUnboundedOrbit: 0, positiveOffsetAlone: 0,
  positiveStartAndGrowing: 0, secondIncreaseImpliesUnboundedOrbit: 0
}
const bySize = Array(size).fill(0)
const finiteCutoffs = Array(size).fill(0)
const twoStepSizes = Array(size).fill(0)
const profiles = new Map()
const table = Array(cap + 1)
let firstTwoSteps
for (const [n, e] of trees()) {
  counts.trees++
  bySize[n - 1]++
  const { growing, c } = classify(e)
  for (let i = 0; i <= cap; i++) {
    table[i] = evaluate(e, i)
    if (i > 0) assert.ok(table[i - 1] <= table[i])
  }
  // The last two points exceed the total number of successors in the tree.
  for (const i of [cap - 1, cap]) assert.equal(table[i], growing ? i + c : c)

  const first = table[0]
  const second = table[first]
  const offset = growing && c > 0
  const unbounded = first > 0 && offset
  const cutoff = unbounded ? cap : second
  // The largest finite result of a tree of this size fits below the cap.
  if (unbounded) {
    for (let i = 0; i <= cap; i++) assert.ok(table[i] > i)
    counts.unbounded++
  } else {
    assert.ok(second < size && second < cap)
    assert.equal(table[second], second)
    finiteCutoffs[second]++
    counts.largestFinite = Math.max(counts.largestFinite, second)
    if (!first) counts.fixedAtZero++
    else if (first === second) counts.positiveOneStep++
    else {
      counts.positiveTwoSteps++
      twoStepSizes[n - 1]++
      firstTwoSteps ??= { nodes: n, expression: show(e), orbit: [0, first, second, table[second]] }
    }
  }

  if (e.hasU && !growing) errors.containsUImpliesGrowing++
  if (growing && !unbounded) errors.growingImpliesUnboundedOrbit++
  if (first && !unbounded) errors.positiveStartImpliesUnboundedOrbit++
  if (offset && !unbounded) errors.positiveOffsetAlone++
  if (first && growing && !unbounded) errors.positiveStartAndGrowing++
  if (second > first && !unbounded) errors.secondIncreaseImpliesUnboundedOrbit++

  // Memoize the independent finite checks by the complete evaluation table.
  const key = table.join(',')
  let profile = profiles.get(key)
  if (!profile) {
    let rank = 0
    while (rank < cap && table[rank] > rank) rank = Math.min(table[rank], cap)
    assert.equal(closure([table]), rank)
    assert.equal(invariant([table]), rank)
    profile = { n, expression: show(e), table: table.slice(), rank, offset }
    profiles.set(key, profile)
  }
  assert.equal(profile.rank, cutoff)
  assert.equal(profile.offset, offset)
}

// Union of transfers. A seed from one rule can enable growth in another.
// Test unordered pairs with repetition of distinct numerical profiles.
const pairs = { tested: 0, largerTogether: 0, jointlyUnboundedOnly: 0 }
const rows = [...profiles.values()]
let firstPair
for (let i = 0; i < rows.length; i++) for (let j = i; j < rows.length; j++) {
  const a = rows[i], b = rows[j]
  const fs = [a.table, b.table]
  const rank = closure(fs)
  assert.equal(rank, invariant(fs))
  const first = Math.max(a.table[0], b.table[0])
  const second = Math.max(a.table[first], b.table[first])
  assert.equal(rank, first > 0 && (a.offset || b.offset) ? cap : second)
  pairs.tested++
  const single = Math.max(a.rank, b.rank)
  if (rank > single) pairs.largerTogether++
  if (rank === cap && single < cap) {
    pairs.jointlyUnboundedOnly++
    if (!firstPair || firstPair.nodes > a.n + b.n) {
      firstPair = { nodes: a.n + b.n, rules: [a.expression, b.expression], cutoffs: [a.rank, b.rank] }
    }
  }
}

// The finite closure algorithm does not require monotonicity or syntax.
// Check all functions on six ranks, including cycles and skipped inputs.
const finite = { ranks: 6, functions: 0, monotone: 0, rawOrbitMisses: 0, monotoneNeedsMoreThanTwo: 0 }
for (let code = 0; code < finite.ranks ** finite.ranks; code++) {
  const f = Array.from({ length: finite.ranks }, (_, i) =>
    Math.floor(code / finite.ranks ** i) % finite.ranks)
  const rank = closure([f])
  assert.equal(rank, invariant([f]))
  const orbit = new Set()
  for (let i = 0; !orbit.has(i); i = f[i]) orbit.add(i)
  const largest = Math.max(...orbit)
  assert.ok(largest <= rank)
  finite.functions++
  if (largest < rank) finite.rawOrbitMisses++
  if (f.every((m, i) => i === 0 || m >= f[i - 1])) {
    finite.monotone++
    assert.equal(rank, largest)
    if (rank > f[f[0]]) finite.monotoneNeedsMoreThanTwo++
  }
}

const result = { size, cap, bySize, counts, finiteCutoffs, twoStepSizes, firstTwoSteps, errors,
  distinctTables: profiles.size, pairs, firstPair, finite }
if (check) {
  assert.deepEqual(bySize, [2, 2, 10, 26, 114, 402, 1722, 6890, 29794, 126626, 556778])
  assert.deepEqual(counts, {
    trees: 722366, fixedAtZero: 229986, positiveOneStep: 122430,
    positiveTwoSteps: 315, unbounded: 369635, largestFinite: 10
  })
  assert.deepEqual(finiteCutoffs, [229986, 67451, 37304, 11308, 5035, 1076, 482, 56, 31, 1, 1])
  assert.deepEqual(twoStepSizes, [0, 0, 0, 0, 0, 0, 0, 3, 3, 123, 186])
  assert.deepEqual(firstTwoSteps, {
    nodes: 8, expression: 'max(succ(0), imax(succ(succ(0)), u))', orbit: [0, 1, 2, 2]
  })
  assert.deepEqual(errors, {
    containsUImpliesGrowing: 110745, growingImpliesUnboundedOrbit: 211085,
    positiveStartImpliesUnboundedOrbit: 122745, positiveOffsetAlone: 44794,
    positiveStartAndGrowing: 58074, secondIncreaseImpliesUnboundedOrbit: 315
  })
  assert.equal(profiles.size, 155)
  assert.deepEqual(pairs, { tested: 12090, largerTogether: 515, jointlyUnboundedOnly: 432 })
  assert.deepEqual(firstPair, {
    nodes: 6, rules: ['succ(0)', 'imax(succ(u), u)'], cutoffs: [1, 0]
  })
  assert.deepEqual(finite, {
    ranks: 6, functions: 46656, monotone: 462, rawOrbitMisses: 6312, monotoneNeedsMoreThanTwo: 44
  })
  console.log('Orbit and transfer checks passed for 722366 trees, 12090 pairs and 46656 finite functions.')
} else {
  console.log(JSON.stringify(result, null, 2))
}
