// Finite experiment for mixed prior discovery. Two domain labels stand
// for arrow shapes. The oracle checks row form, names and chronology only.
// It does not run LeanPort or predict admission fuel or typing.
import assert from 'node:assert/strict'

const def = (name, body = [], input = 0) => ({name, input, output: input, plain: true, body})
const ax = (name, a = 0) => def(name, null, a)
const wrong = name => ({...ax(name), output: 1})
const unsafe = name => ({...ax(name), plain: false})
const hit = (env, x) => env.find(row => row.name === x)

// Original mixed syntax, with a separate check for each ordered dictionary.
// An assumption is a terminal. An empty forwarding body is an identity.
function accepts(env, batch, prior, a, targets = []) {
  const seen = []
  function add(r) {
    if (!r || !r.plain || r.input !== a || r.output !== a || seen.includes(r.name)) return false
    if (r.body !== null && (!Array.isArray(r.body) || r.body.some(x => !seen.includes(x)))) return false
    seen.push(r.name)
    return true
  }
  for (const x of prior) if (!add(hit(env, x))) return false
  for (const r of batch) if (r.name === 'Nat' || hit(env, r.name) || !add(r)) return false
  return targets.every(x => seen.includes(x))
}
function* orders(xs, prefix = []) {
  yield prefix
  for (const x of xs) yield* orders(xs.filter(y => y !== x), [...prefix, x])
}

// Project only a well-formed assumption a -> a and keep its actual header.
// Never discard bad rows. An earlier bad hit still shadows every later hit.
function project(r) {
  return r.body === null && r.plain && r.input === r.output ? {...r, body: []} : r
}
function discover(env, batch, passes, targets = []) {
  const old = env.map(project), rs = batch.map(project)
  const a = rs.at(-1)?.input ?? (targets.length ? hit(old, targets[0])?.input : 0)
  const keys = old.map(r => r.name).filter((x, i, xs) => xs.lastIndexOf(x) === i)
  const grown = []
  for (let n = passes ?? keys.length; n; --n) for (const x of keys) {
    if (grown.includes(x)) continue
    const r = hit(old, x)
    if (r.plain && r.input === a && r.output === a && Array.isArray(r.body) &&
        r.body.every(child => grown.includes(child))) grown.push(x)
  }
  const need = new Set(rs.flatMap(r => Array.isArray(r.body) ? r.body : []))
  for (const x of targets) need.add(x)
  for (const r of rs) need.delete(r.name)
  const prior = []
  for (let i = grown.length - 1; i >= 0; --i) {
    const x = grown[i]
    if (!need.delete(x)) continue
    prior.unshift(x)
    for (const y of hit(old, x).body) need.add(y)
  }
  // The projected sweep does not authorize a request. Check the originals.
  if (!accepts(env, batch, prior, a, targets)) return null
  return {a, prior, extra: grown.length - prior.length}
}

const stats = {cases: 0, orders: 0, accepted: 0, ties: 0, extra: 0, singleSweepMiss: 0,
  oldTerminal: 0, lastTerminal: 0, bothTerminal: 0, secondDomain: 0}
function compare(env, batches) {
  const keys = [...new Set(env.map(r => r.name))]
  const dictionaries = [...orders(keys)]
  for (const rs of batches) {
    stats.cases++
    const viable = []
    for (const prior of dictionaries) for (const a of [0, 1]) {
      stats.orders++
      if (accepts(env, rs, prior, a)) viable.push({a, prior})
    }
    const result = discover(env, rs)
    assert.equal(result !== null, viable.length > 0)
    if (!result) continue
    stats.accepted++
    const {a, prior, extra} = result
    assert.ok(viable.some(d => d.a === a && d.prior.join() === prior.join()))
    if (rs.length) assert.ok(viable.every(d => d.a === a))
    assert.equal(prior.length, new Set(prior).size)
    // Least by membership, and realized by an actual successful order.
    for (const x of keys) assert.equal(prior.includes(x), viable.every(d => d.prior.includes(x)))
    const shortest = viable.filter(d => d.prior.length === prior.length)
    if (new Set(shortest.map(d => d.prior.join())).size > 1) stats.ties++
    if (extra) stats.extra++
    if (!discover(env, rs, 1)) stats.singleSweepMiss++
    const terminal = prior.some(x => hit(env, x).body === null)
    if (terminal) stats.oldTerminal++
    if (rs.at(-1)?.body === null) stats.lastTerminal++
    if (terminal && rs.some(r => r.body === null)) stats.bothTerminal++
    if (a === 1) stats.secondDomain++
  }
}

const call = [def('f', ['p'])]
const chain = [def('p', ['q']), def('q', ['r']), ax('r')]
assert.equal(discover(chain, call, 2), null)
assert.deepEqual(discover(chain, call).prior, ['r', 'q', 'p'])
assert.equal(discover([wrong('p'), ...chain], call), null)
assert.deepEqual(discover([...chain, wrong('p')], call).prior, ['r', 'q', 'p'])
assert.equal(discover([unsafe('p'), ax('p')], call), null)
assert.equal(discover([], [def('f', ['g']), ax('g')]), null)
assert.equal(discover([], [ax('f'), def('g', ['f'])]).prior.length, 0)
assert.deepEqual(discover([ax('p', 1), def('q', [], 1)], [def('f', ['p'], 1), ax('g', 1)]),
  {a: 1, prior: ['p'], extra: 1})
assert.equal(discover([], [def('f'), wrong('g')]), null)
assert.deepEqual(discover([ax('Nat')], [def('f', ['Nat'])]).prior, ['Nat'])

// Head evaluation only, on the acyclic controls below. A name can be
// required for syntax even if its declaration is never unfolded.
function head(env, word) {
  let d = 0
  const r = [...word], visited = []
  while (r.length) {
    const row = hit(env, r[0])
    visited.push(row.name)
    if (row.body === null) break
    r.shift()
    r.unshift(...row.body)
    d++
  }
  return {d, r, visited}
}
const missing = [def('p', ['q', 'i']), ax('q')]
const original = [...missing, def('i')]
const stopped = head([...call, ...missing], ['f'])
assert.deepEqual(stopped, {d: 2, r: ['q', 'i'], visited: ['f', 'p', 'q']})
assert.deepEqual(head([...call, ...original], ['f']), stopped)
assert.equal(discover(missing, call), null)
assert.equal(accepts(original, call, ['q', 'p'], 0), false)
assert.deepEqual(discover(original, call).prior, ['q', 'i', 'p'])
assert.ok(accepts(original, call, ['i', 'q', 'p'], 0))
const executedProjection = head([...call, ...original].map(project), ['f'])
assert.deepEqual(executedProjection, {d: 4, r: [], visited: ['f', 'p', 'q', 'i']})
// Replacing every assumption with an identity built from its input
// alone would spuriously repair this mismatched header.
assert.equal(discover([wrong('p')], call), null)
assert.deepEqual(discover([def('p', [], wrong('p').input)], call).prior, ['p'])

const variants = name => [
  ax(name), ax(name, 1), wrong(name), unsafe(name), def(name, '?'),
  ...[[], ['p'], ['q'], ['r'], ['f'], ['q', 'r'], ['p', 'p']].map(w => def(name, w)),
  ...[[], ['p'], ['f'], ['q', 'r']].map(w => def(name, w, 1))
]
const batches = [[], [ax('Nat')], [ax('p')], [def('f'), ax('f')]]
for (const f of [...variants('f'), def('f', ['g'])]) {
  batches.push([f])
  for (const g of variants('g')) batches.push([f, g])
}
for (const p of variants('p')) for (const q of variants('q')) for (const r of variants('r')) {
  compare([p, q, r], batches)
  compare([wrong('p'), p, q, r], batches)
  compare([p, q, r, wrong('p')], batches)
}
for (const count of Object.values(stats)) assert.ok(count > 0)
// Check named queries as well as incoming roots. Compile summaries in a
// selected order. Compare each result with direct head expansion on the
// unmodified table, including the untouched part of every enclosing word.
function summarize(rows, targets) {
  const table = new Map()
  function scan(word) {
    let d = 0
    for (const [i, x] of word.entries()) {
      const sub = table.get(x)
      d += sub.d
      if (sub.r.length) return {d, r: [...sub.r, ...word.slice(i+1)]}
    }
    return {d, r: []}
  }
  for (const row of rows) {
    if (row.body === null) table.set(row.name, {d: 0, r: [row.name]})
    else {
      const {d, r} = scan(row.body)
      table.set(row.name, {d: d+1, r})
    }
  }
  return scan(targets)
}
const named = {cases: 0, orders: 0, accepted: 0, stopped: 0, full: 0,
  extraRoots: 0, emptyBatchDomainOne: 0, hiddenSuffix: 0, erroneousShortcut: 0}
function queries(env, batches, words) {
  const candidates = [...orders([...new Set(env.map(r => r.name))])]
  for (const rs of batches) {
    const bare = discover(env, rs)
    for (const word of words) {
      named.cases++
      const choices = []
      for (const prior of candidates) for (const a of [0, 1]) {
        named.orders++
        if (accepts(env, rs, prior, a, word)) choices.push({a, prior})
      }
      const got = discover(env, rs, undefined, word)
      assert.equal(got !== null, choices.length > 0)
      if (!got) continue
      named.accepted++
      assert.ok(bare)
      assert.ok(choices.some(c => c.a === got.a && c.prior.join() === got.prior.join()))
      assert.ok(choices.every(c => c.a === got.a && got.prior.every(x => c.prior.includes(x))))
      const rows = [...got.prior.map(x => hit(env, x)), ...rs]
      const {d, r} = head([...rs, ...env], word)
      assert.deepEqual(summarize(rows, word), {d, r})
      if (got.prior.length > bare.prior.length) named.extraRoots++
      if (!rs.length && got.a === 1) named.emptyBatchDomainOne++
      if (r.length) {
        named.stopped++
        if (r.length > 1) named.hiddenSuffix++
        if (summarize(rows.map(project), word).r.length === 0) named.erroneousShortcut++
      } else named.full++
    }
  }
}
const words = [['p'], ['p','p'], ['p','r'], ['f'], ['f','p'], ['q','f','r'],
  ['f','q','f'], ['g','p'], ['g','g'], ['f','missing']]
const incoming = [[], [ax('f')], [ax('f',1)], [def('f',['q','p'])],
  [def('f',['p'],1)], [ax('f'),def('g',['f','p'])], [def('f'),ax('g',1)]]
for (const p of variants('p')) for (const q of variants('q')) for (const r of variants('r'))
  queries([p,q,r], incoming, words)
assert.equal(named.erroneousShortcut, named.stopped)
for (const count of Object.values(named)) assert.ok(count > 0)
console.log(JSON.stringify({stats, stopped, executedProjection, named}))
