// Finite tests for unary head rewriting with first-hit lookup.
// [] forwards to its argument, null is an assumption, '?' an invalid row.
// Missing and Held stop at the head. Escapes and Outside are inconclusive
// for the underlying evaluator. This script does not execute LeanPort.
import assert from 'node:assert/strict'

function analyze(env, query) {
  const first = new Map(), active = new Map(), trace = []
  for (const [n, body] of env) if (!first.has(n)) first.set(n, body)
  function visit(word) {
    for (let i = 0; i < word.length; ++i) {
      const n = word[i], body = first.get(n)
      if (!Array.isArray(body)) {
        const kind = first.has(n) ? (body === null ? 'Held' : 'Outside') : 'Missing'
        return {kind, rest: word.slice(i)}
      }
      if (active.has(n)) return {kind: 'Infinite', start: active.get(n), rest: word.slice(i)}
      active.set(n, trace.length)
      trace.push(n)
      const result = visit(body)
      active.delete(n)
      if (result.kind !== 'Escapes') {
        result.rest.push(...word.slice(i+1))
        return result
      }
      // On return, n is no longer active. The next sibling can call n again.
    }
    return {kind: 'Escapes', rest: []}
  }
  return {...visit(query), trace}
}

// Direct bounded substitution, without a visited set or recursion. Check
// for a terminal only if there is a round left to inspect the head.
function direct(env, query, cap) {
  const stack = [...query].reverse(), trace = []
  let kind = 'Spent'
  while (trace.length < cap) {
    if (!stack.length) { kind = 'Escapes'; break }
    const n = stack.at(-1)
    const row = env.find(([name]) => name === n)
    if (!row) { kind = 'Missing'; break }
    if (row[1] === null) { kind = 'Held'; break }
    if (row[1] === '?') { kind = 'Outside'; break }
    trace.push(stack.pop())
    for (let i = row[1].length; i > 0; --i) stack.push(row[1][i-1])
  }
  return {kind, trace, rest: stack.reverse()}
}

const stats = {tables: 0, queries: 0, caps: 0, Escapes: 0, Missing: 0, Held: 0, Outside: 0,
  Infinite: 0, growing: 0, maxFinite: 0, maxPeriod: 0, maxGrowth: 0}
function compare(env, query) {
  const result = analyze(env, query)
  const {kind, trace, rest, start} = result
  const d = trace.length, cycle = kind === 'Infinite', period = cycle ? d - start : 0
  stats.queries++
  stats[kind]++
  if (!cycle) stats.maxFinite = Math.max(stats.maxFinite, d)
  else {
    // The revisited head may have acquired an extra pending segment.
    // Test both the repeated trace and the exact residual after three laps.
    const before = direct(env, query, start).rest
    const growth = rest.length - before.length
    assert.ok(period > 0 && growth >= 0)
    assert.equal(rest[0], before[0])
    assert.deepEqual(rest.slice(1 + growth), before.slice(1))
    const push = rest.slice(1, 1 + growth)
    const after = direct(env, query, start + 3*period)
    assert.deepEqual(after.rest, [before[0], ...push, ...push, ...push, ...before.slice(1)])
    if (growth) stats.growing++
    stats.maxPeriod = Math.max(stats.maxPeriod, period)
    stats.maxGrowth = Math.max(stats.maxGrowth, growth)
  }
  for (const cap of new Set([0, 1, Math.max(0, d-1), d, d+1, 17, 41])) {
    stats.caps++
    const got = direct(env, query, cap)
    const spent = cycle || cap <= d
    assert.equal(got.kind, spent ? 'Spent' : kind)
    assert.equal(got.trace.length, spent ? cap : d)
    if (cap === d || !spent) assert.deepEqual(got.rest, rest)
    for (let i = 0; i < got.trace.length; ++i) {
      const at = i < d ? i : start + ((i-start) % period)
      assert.equal(got.trace[i], trace[at])
    }
  }
}

// Explicit controls. Repetition of an entire pending word would miss
// growing cycles. A global visited set incorrectly flags sequential use.
const self = [['a', ['a', 'a']]]
const mutual = [['a', ['b', 'x']], ['b', ['a', 'b']]]
assert.deepEqual(analyze(self, ['a']), {kind: 'Infinite', start: 0, trace: ['a'], rest: ['a', 'a']})
assert.deepEqual(analyze(mutual, ['a', 'x']),
  {kind: 'Infinite', start: 0, trace: ['a', 'b'], rest: ['a', 'b', 'x', 'x']})
const shared = [['a', ['b', 'b']], ['b', []]]
assert.deepEqual(analyze(shared, ['a', 'a']),
  {kind: 'Escapes', trace: ['a', 'b', 'b', 'a', 'b', 'b'], rest: []})
assert.equal(direct(shared, ['a', 'a'], 6).kind, 'Spent')
assert.equal(direct(shared, ['a', 'a'], 7).kind, 'Escapes')
const hidden = [['a', ['b', 'a']], ['b', null]]
assert.deepEqual(analyze(hidden, ['a', 'x']),
  {kind: 'Held', trace: ['a'], rest: ['b', 'a', 'x']})
assert.equal(analyze([['a', null], ...self], ['a']).kind, 'Held')
assert.equal(analyze([...self, ['a', null]], ['a']).kind, 'Infinite')
assert.equal(analyze([['a', '?'], ...self], ['a']).kind, 'Outside')
for (const cap of [0, 1, 2, 31, 100000, 1000000]) {
  const result = direct(mutual, ['a', 'x'], cap)
  assert.equal(result.kind, 'Spent')
  assert.equal(result.rest.length, 2 + cap)
  for (let i = 0; i < cap; ++i) assert.equal(result.trace[i], i % 2 ? 'b' : 'a')
}

// All bodies and queries through length two on a,b,c and the absent x.
// The second key schedule also enumerates shadowing, leaving c absent.
const letters = ['a', 'b', 'c', 'x']
const words = [[], ...letters.map(x => [x]), ...letters.flatMap(x => letters.map(y => [x,y]))]
const choices = [null, '?', ...words]
for (const last of ['c', 'a']) for (const a of choices) for (const b of choices) for (const c of choices) {
  const env = [['a', a], ['b', b], [last, c]]
  stats.tables++
  for (const w of words) compare(env, w)
}
for (const value of Object.values(stats)) assert.ok(value > 0)
console.log(JSON.stringify(stats))
