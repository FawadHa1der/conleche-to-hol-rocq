// Small model for GatesCount. The runner sees only lambda syntax,
// inert atoms, and gates. It uses closures for de Bruijn variables.
// Costs are checked against a separate scan of demanded source nodes.
import assert from 'node:assert/strict'

const lam = body => ['λ', body]
const app = (f, x) => ['@', f, x]
const id = lam(0)
const choose = (b, x, y) => app(app(lam(lam(b ? 1 : 0)), x), y)
const delay = (k, x) => k ? app(id, delay(k - 1, x)) : x
const dup = lam(app(0, 0))
const omega = app(dup, dup)
const gate = (i, t, l, r) => ['gate', i, t, l, r]

// Charge one step per maximal lambda batch. All normal lambdas in
// this test fragment are closed. Index values are forced only in
// compatible(), never in a gate reduction.
function run(term, fuel, active = false) {
  const args = []
  let env = []
  for (;;) {
    if (fuel <= 0) return null
    if (Number.isInteger(term)) {
      const value = env[term]
      term = value[0]
      env = value[1]
    } else if (term[0] === '@') {
      args.push([term[2], env])
      term = term[1]
    } else if (term[0] === 'λ' && args.length) {
      fuel--
      do {
        env = [args.pop(), ...env]
        term = term[1]
      } while (term[0] === 'λ' && args.length)
    } else if (term[0] === 'gate') {
      const [, i, t, l, r] = term
      const tag = run(t, fuel - 1)
      if (tag === null) return null
      if (tag !== 'L' && tag !== 'R') return active ? gate(i, tag, l, r) : term
      term = tag === 'L' ? l : r
      fuel -= 2
    } else {
      assert.equal(args.length, 0)
      return term
    }
  }
}

function *shapes(n) {
  if (n === 0) { yield null; return }
  for (let k = 0; k < n; k++) for (const l of shapes(k)) {
    for (const r of shapes(n - 1 - k)) yield [l, r]
  }
}
const bit = (x, i) => Boolean(x & (1 << i))
function label(shape, choices) {
  let n = 0, leaves = 0
  function visit(node) {
    if (!node) return leaves++ % 2 ? 'B' : 'A'
    const pos = n++
    return {pos, b: bit(choices, pos), j: (3 * pos + choices) % 6, k: 7 - pos,
            l: visit(node[0]), r: visit(node[1])}
  }
  return visit(shape)
}
function write(a, mask) {
  if (typeof a === 'string') return a
  const idx = mask === null ? omega :
    delay(a.k, choose(a.b !== bit(mask, a.pos), 'P', 'Q'))
  return gate(idx, delay(a.j, choose(a.b, 'L', 'R')), write(a.l, mask), write(a.r, mask))
}
function expected(a) {
  let threshold = 1, offset = 0
  while (typeof a !== 'string') {
    threshold = Math.max(threshold, offset + a.j + 3)
    offset += 2
    a = a.b ? a.l : a.r
  }
  return {threshold, answer: a}
}
// A model of the branch agreement constraint for these ballots only.
// Path-only checking deliberately ignores the unforced branches.
function compatible(term, pathOnly) {
  if (term[0] !== 'gate') return true
  const [, i, t, l, r] = term
  const tag = run(t, 12)
  assert(tag === 'L' || tag === 'R')
  if (run(i, 12) !== (tag === 'L' ? 'P' : 'Q')) return false
  return pathOnly ? compatible(tag === 'L' ? l : r, true) :
    compatible(l, false) && compatible(r, false)
}
const stats = {layouts: 0, programs: 0, fuelCases: 0, pathFalsePositives: 0}
for (let n = 0; n <= 5; n++) for (const shape of shapes(n)) {
  for (let b = 0; b < 2 ** n; b++) {
    stats.layouts++
    const a = label(shape, b)
    const {threshold, answer} = expected(a)
    const seen = new Set()
    for (let mask = 0; mask < 2 ** n; mask++) {
      const term = write(a, mask)
      seen.add(JSON.stringify(term))
      stats.programs++
      assert.equal(compatible(term, false), mask === 0)
      if (mask && compatible(term, true)) stats.pathFalsePositives++
      for (let f = 0; f <= threshold + 1; f++) {
        assert.equal(run(term, f), f < threshold ? null : answer)
        stats.fuelCases++
      }
    }
    assert.equal(seen.size, 2 ** n)
    const changed = write(a, null)
    assert.equal(run(changed, threshold), answer)
    assert.equal(run(changed, threshold - 1), null)
  }
}
// A reached miss defeats syntax invariance even though its cost is
// unchanged. The public gate still contains the unreduced major.
const miss = i => gate('Q', choose(false, 'L', 'R'), omega, gate(i, app(id, id), 'A', 'B'))
for (const i of ['P', 'Q']) {
  assert.equal(run(miss(i), 4), null)
  assert.deepEqual(run(miss(i), 5), gate(i, app(id, id), 'A', 'B'))
  assert.deepEqual(run(miss(i), 5, true), gate(i, id, 'A', 'B'))
}
assert.notDeepEqual(run(miss('P'), 5), run(miss('Q'), 5))
console.log(stats)
if (process.argv.includes('--check')) assert.deepEqual(stats, {
  layouts: 1619, programs: 46949, fuelCases: 464773, pathFalsePositives: 11764
})
