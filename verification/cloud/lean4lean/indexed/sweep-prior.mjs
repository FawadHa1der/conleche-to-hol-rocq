// Independent finite model of prior selection. Domains are two labels.
// "checked" below is only a chronological name check, not LeanPort.
import assert from 'node:assert/strict'

const row = (name, word = [], domain = 0) => ({name, domain, word})
const first = (env, name) => env.find(r => r.name === name)
const canRead = (r, a, ns) =>
  r?.domain === a && Array.isArray(r.word) && r.word.every(x => ns.includes(x))

function checked(env, rs, ns, a) {
  const known = []
  for (const x of ns) {
    if (known.includes(x) || !canRead(first(env, x), a, known)) return false
    known.push(x)
  }
  for (const r of rs) {
    if (first(env, r.name) || r.name === 'Nat' || known.includes(r.name) ||
        !canRead(r, a, known)) return false
    known.push(r.name)
  }
  return true
}

function* orders(names, prefix = []) {
  yield prefix
  for (const x of names)
    yield* orders(names.filter(y => y !== x), [...prefix, x])
}

function infer(env, rs, passes, prune = true) {
  const a = rs.at(-1)?.domain ?? 0
  // nodup keeps the last occurrence of each key. Lookup always uses the first.
  const keys = env.map(r => r.name).filter((x,i,xs) => xs.lastIndexOf(x) === i)
  const ns = []
  for (let i=0; i<(passes ?? keys.length); i++)
    for (const x of keys)
      if (!ns.includes(x) && canRead(first(env, x), a, ns)) ns.push(x)
  const titles = new Set(rs.map(r => r.name))
  const need = new Set(rs.flatMap(r => r.word ?? []).filter(x => !titles.has(x)))
  const result = []
  for (const x of ns.reverse()) if (!prune || need.has(x)) {
    result.unshift(x)
    need.delete(x)
    for (const child of first(env, x).word) need.add(child)
  }
  return checked(env, rs, result, a) ? result : null
}

const stats = {cases:0, orders:0, accepted:0, singleSweepMiss:0, unprunedOversize:0, ties:0}
function check(env, batches) {
  const keys = [...new Set(env.map(r => r.name))]
  const choices = [...orders(keys)]
  for (const rs of batches) {
    stats.cases++
    const viable = []
    for (const ns of choices) for (const a of [0,1]) {
      stats.orders++
      if (checked(env, rs, ns, a)) viable.push(ns)
    }
    const got = infer(env, rs)
    assert.equal(got !== null, viable.length > 0)
    if (!got) continue
    stats.accepted++
    assert.ok(viable.some(ns => ns.join() === got.join()))
    assert.ok(viable.every(ns => got.every(x => ns.includes(x))))
    assert.equal(new Set(got).size, got.length)
    const shortest = new Set(viable.filter(ns => ns.length === got.length).map(ns => ns.join()))
    if (shortest.size > 1) stats.ties++
    if (!infer(env, rs, 1)) stats.singleSweepMiss++
    if (infer(env, rs, undefined, false).length > got.length) stats.unprunedOversize++
  }
}

const chain = [row('p',['q']), row('q',['r']), row('r')]
const call = [row('f',['p','p'])]
assert.equal(infer(chain, call, 2), null)
assert.deepEqual(infer(chain, call), ['r','q','p'])
assert.equal(infer([row('p',null), ...chain], call), null)
assert.deepEqual(infer([...chain, row('p',null)], call), ['r','q','p'])
assert.deepEqual(infer(chain, [row('f',['r'])]), ['r'])
assert.equal(infer(chain, [row('f',['g']), row('g')]), null)
assert.equal(infer(chain, [row('f',['r'],1)]), null)
assert.deepEqual(infer([row('Nat')], [row('f',['Nat'])]), ['Nat'])

const variants = n => [
  null, [], ['p'], ['q'], ['r'], ['f'], ['p','r'], ['p','p']
].map(w => row(n,w)).concat(row(n,[],1),row(n,['p'],1))
const batches = [[], [row('Nat')], [row('p')], [row('f'),row('f')]]
for (const f of [...variants('f'),row('f',['g'])]) {
  batches.push([f])
  for (const g of [...variants('g'),row('g',['f'],1)]) batches.push([f,g])
}
for (const p of variants('p')) for (const q of variants('q')) for (const r of variants('r')) {
  const env = [p,q,r]
  check(env,batches)
  check([row('p'),...env],batches)
  check([...env,row('p')],batches)
}
assert.ok(stats.singleSweepMiss > 0 && stats.unprunedOversize > 0 && stats.ties > 0)
console.log(JSON.stringify(stats))
