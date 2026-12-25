// Independent finite graph models. A row is [name, null] for an
// assumption, [name, word] for a forwarder or [name, '?'] for an
// unrecognized instruction. Chronology checks references and freshness
// only. No claim of LeanPort admission, typing or kernel execution.
import assert from 'node:assert/strict'

const hooks = new Set(['reduceNat', 'reduceBool'])
const hit = (env, x) => env.find(([n]) => n === x)?.[1]
const status = body => body === undefined ? 'missing' :
  body === null ? 'held' : body === '?' ? 'outside' : 'forward'
const base = {steps: 0n, rest: [], alarm: null}
const missing = x => ({...base, rest: [x]})

// Summarize in chronological order. An old body is never revisited.
// The bare-constant alarm is conditional. A nonempty pending suffix
// prevents every callback in the component that precedes it.
function compose(table, word) {
  let steps = 0n
  for (let i = 0; i < word.length; i++) {
    const part = table.get(word[i]) ?? missing(word[i])
    const alarm = i + 1 === word.length && part.alarm !== null ?
      steps + part.alarm : null
    steps += part.steps
    if (part.rest.length || i + 1 === word.length)
      return {steps, rest: [...part.rest, ...word.slice(i+1)], alarm}
  }
  return base
}
function install(table, [n, body]) {
  if (table.has(n) || (Array.isArray(body) && body.some(x => !table.has(x)))) return false
  const forward = Array.isArray(body)
  const inner = forward ? compose(table, body) : missing(n)
  const alarm = body !== '?' && hooks.has(n) ? 0n :
    inner.alarm === null ? null : inner.alarm + 1n
  table.set(n, {steps: inner.steps + BigInt(forward), rest: inner.rest, alarm})
  return true
}

// A separate implementation of the indexed NeutralCost recurrence.
// Process words by folding right, independent of the name-based alarm.
function indexed(rows) {
  const costs = []
  // Keep the original suffix alongside the expanded result. When an
  // earlier position stops, discard the calculation for that suffix.
  function evaluate(word) {
    let d = 0, r = []
    for (let i=word.length-1; i>=0; --i) {
      const [e, t] = costs[word[i]]
      if (t.length) {
        d = e
        r = [...t, ...word.slice(i+1)]
      } else d += e
    }
    return [d, r]
  }
  for (const row of rows) {
    if (row === null) costs.push([0, [costs.length]])
    else {
      const [d, r] = evaluate(row)
      costs.push([1+d, r])
    }
  }
  return evaluate
}

// Substitute one raw head at a time in the original first-hit table.
// A bare callback is seen only after successful lookup and only if
// its immediate argument is the bare payload, never an application.
function direct(env, query, bare = false, fuel = 3, rounds = Infinity) {
  let rest = query, steps = 0
  while (true) {
    if (steps >= rounds || fuel < (steps ? 3 : 2)) return {steps, kind:'budget'}
    if (!rest.length) return {steps, rest, kind:'exposed'}
    const [x, ...tail] = rest
    const body = hit(env, x), kind = status(body)
    if (kind === 'missing' || kind === 'outside') return {steps, rest, kind}
    if (bare && !tail.length && hooks.has(x)) return {steps, kind:'native'}
    if (kind === 'held') return {steps, rest, kind}
    rest = [...body, ...tail]
    steps++
  }
}
function* words(alphabet, size) {
  yield []
  if (size) for (const x of alphabet) for (const tail of words(alphabet, size-1))
    yield [x, ...tail]
}
function* chronological(keys, pos=0, prior=[]) {
  if (pos === keys.length) { yield prior; return }
  for (const body of [null, '?', ...words(keys.slice(0,pos), 2)])
    yield* chronological(keys, pos+1, [...prior, [keys[pos], body]])
}
const stats = {tables:0, queries:0, indexed:0, alarm:0, forwardAlarm:0, hidden:0,
  exposed:0, held:0, missing:0, outside:0, boundaries:0}
const keys = ['v','reduceBool','id','reduceNat']
const tests = [...words([...keys,'z'], 3)]
for (const env of chronological(keys)) {
  stats.tables++
  const table = new Map()
  for (const row of env) assert.ok(install(table, row))
  const encode = word => word.map(n => keys.indexOf(n))
  const plan = env.some(([,body]) => body === '?') ? null :
    indexed(env.map(([,b]) => b === null ? b : encode(b)))
  for (const query of tests) {
    stats.queries++
    const q = compose(table, query)
    const actual = direct(env, query)
    stats[actual.kind]++
    assert.equal(q.steps, BigInt(actual.steps))
    assert.deepEqual(q.rest, actual.rest)
    if (plan && !query.includes('z')) {
      const [d, r] = plan(encode(query))
      stats.indexed++
      assert.equal(BigInt(d), q.steps)
      assert.deepEqual(r.map(i => keys[i]), q.rest)
    }
    const bare = direct(env, query, true)
    assert.equal(q.alarm, bare.kind === 'native' ? BigInt(bare.steps) : null)
    if (q.alarm !== null) {
      stats.alarm++
      if (q.alarm < q.steps) stats.forwardAlarm++
    } else {
      assert.deepEqual(bare, actual)
      // Some individual call would trip in isolation, but its alarm
      // is shielded by a suffix or never reached in this full word.
      if (query.some(x => table.get(x)?.alarm != null)) stats.hidden++
    }
    // 'outside' and 'exposed' require the real checker to continue.
    // Compare resource boundaries only for conclusive head answers.
    for (const [trigger, result] of [[false,actual],[true,bare]]) {
      if (result.kind === 'outside' || result.kind === 'exposed') continue
      const k = Number(trigger ? q.alarm ?? q.steps : q.steps)
      for (const f of [0,1,2,3]) for (const cap of [k,k+1]) {
        const expected = f >= (k ? 3 : 2) && k < cap ? result.kind : 'budget'
        assert.equal(direct(env,query,trigger,f,cap).kind,expected)
        stats.boundaries++
      }
    }
  }
}

// Freshness and chronology are stronger than successful head execution.
// Only finite timeouts are tested on adversarial raw tables.
const hostile = {tables:0, chronological:0, timeout:0, held:0, missing:0,
  outside:0, exposed:0, duplicate:0}
const small = ['v','reduceNat','id']
const bodies = [null,'?',...words(small,2)]
for (const a of bodies) for (const b of bodies) for (const c of bodies) {
  for (const last of ['id','v']) {
    const env = [['v',a],['reduceNat',b],[last,c]]
    const table = new Map()
    const ok = env.every(row => install(table,row))
    hostile.tables++
    if (ok) hostile.chronological++
    if (last === 'v') { hostile.duplicate++; assert.ok(!ok) }
    for (const x of small) {
      const kind = direct(env,[x],false,3,16).kind
      hostile[kind === 'budget' ? 'timeout' : kind]++
      if (ok) assert.ok(kind !== 'budget' && kind !== 'missing')
    }
  }
}
assert.equal(hostile.chronological, 3*5*9)
const callbacks = [['v',null], ['reduceBool',null], ['reduceNat',['reduceBool']], ['b',['reduceBool']], ['c',['reduceNat']]]
assert.deepEqual(direct(callbacks,['b'],true),{steps:1,kind:'native'})
assert.deepEqual(direct(callbacks,['c'],true),{steps:1,kind:'native'})
assert.deepEqual(direct(callbacks,['c','b'],true),{steps:2,kind:'held',rest:['reduceBool','b']})
const special = [['reduceNat', ['reduceNat']], ['reduceNat', null]]
assert.equal(direct(special,['reduceNat'],false,3,20).kind,'budget')
assert.equal(direct(special,['reduceNat'],true).kind,'native')
assert.equal(direct([...special].reverse(),['reduceNat']).kind,'held')
assert.equal(direct([],['reduceNat'],true).kind,'missing')
const hidden = [['s',null], ['broken','?'], ['p',['s','p','broken','missing']]]
assert.deepEqual(direct(hidden,['p']), {kind:'held', steps:1, rest:['s','p','broken','missing']})
assert.equal(hidden.every(install.bind(null,new Map())), false)

// Cost and first exception for a DAG whose expansion trace cannot be
// enumerated here. This checks the formula, not a concrete LeanPort run.
const giant = new Map()
assert.ok(install(giant,['g0',[]]))
for (let i=1; i<=128; i++) assert.ok(install(giant,['g'+i,['g'+(i-1),'g'+(i-1)]]))
assert.ok(install(giant,['reduceBool',null]))
const huge = compose(giant,['g128','reduceBool'])
assert.equal(huge.steps, (1n<<129n)-1n)
assert.equal(huge.alarm, huge.steps)
assert.equal(compose(giant,['g128','reduceBool','missing']).alarm, null)
console.log(JSON.stringify({stats,hostile,expansions:String(huge.steps)}))
