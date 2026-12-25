// Finite model of tagged forwarding. Run with node peel/experiments.mjs.
// At exposure compare the remaining core depth, leaving evaluation of the
// payload and all typing, admission and support questions to LeanPort.
import assert from 'node:assert/strict'

const OUT = 'timeout', HOOK = 'callback', MISS = 'missing'
const native = i => i===0 || i===2
const forward = (h,...word) => ({h,word})
const eta = h => ({h,freeze:true})
const hold = {hold:true}
const expose = slots => slots>0 ? 'core '+slots : OUT

// Explicit stack and depth counters. m is rounds and f predecessor fuel.
// The previous lambda's beta and its metadata run before the next lookup.
// Each round resets the local budget.
function execute(rows,word,bare,m,f) {
  const stack = word.slice().reverse()
  let pending
  while (m-- > 0) {
    let slots = f+1
    if (pending) {
      --slots
      for (let i=0; i<pending.h; ++i) --slots
      if (slots<1) return OUT
      if (pending.freeze) return 'eta '+stack.reverse()
    }
    if (!stack.length) return expose(slots)
    if (slots<2) return OUT
    const i = stack.pop(), row = rows[i]
    if (!row) return MISS
    if (bare && !stack.length && native(i)) return HOOK
    if (row.hold) return 'hold '+[i,...stack.reverse()]
    pending = row
    if (row.word)
      for (let j=row.word.length-1; j>=0; --j) stack.push(row.word[j])
  }
  return OUT
}

// Bottom-up summaries for a bare argument. An alarm refers only to a
// forwarding call. The residual instruction performs its own native test.
function block(rest) {
  return {rest,d:0n,high:0,prior:0,last:0,alarm:null}
}
function append(a,b) {
  assert.equal(a.rest.length,0)
  return {
    rest:b.rest, d:a.d+b.d, high:Math.max(a.high,b.high),
    prior:b.d ? Math.max(a.high,b.prior) : a.prior,
    last:b.d ? b.last : a.last,
    alarm:b.alarm && {at:a.d+b.alarm.at,need:Math.max(a.high,b.alarm.need)}
  }
}

function install(rows) {
  const cache = []
  function plan(word) {
    let q = block([])
    for (let j=0; j<word.length; ++j) {
      const i = word[j]
      q = append(q,cache[i] ?? block([i]))
      if (q.rest.length)
        return {...q,rest:q.rest.concat(word.slice(j+1)),alarm:j+1===word.length ? q.alarm : null}
      // A nonempty tail masks every native callback inside this row.
      // append always uses only the new rightmost alarm.
    }
    return q
  }
  rows.forEach(({word,h},i)=>{
    if (!word) return cache.push(block([i]))
    const q = append({rest:[],d:1n,high:h+2,last:h,prior:0},plan(word))
    if (native(i)) q.alarm = {at:0n,need:0}
    cache.push(q)
  })
  return plan
}

function predict(rows,{rest,d,high,prior,last,alarm},bare,m,f) {
  if (bare && alarm)
    return alarm.at<m && f>=1 && f>=alarm.need ? HOOK : OUT
  if (d>=m) return OUT
  if (!d && !rest.length) return expose(f+1)
  if (f<1) return OUT
  if (!rest.length) return prior<=f ? expose(f-last) : OUT
  if (high>f) return OUT
  const [i,...tail] = rest, row = rows[i]
  if (!row) return MISS
  if (bare && !tail.length && native(i)) return HOOK
  if (row.hold) return 'hold '+rest
  assert(row.freeze)
  return d+1n<m && row.h<f ? 'eta '+tail : OUT
}

function* words(n) {
  yield []
  for (let i=0; i<n; ++i) {
    yield [i]
    for (let j=0; j<n; ++j) yield [i,j]
  }
}
function* dags(n,rows=[]) {
  if (rows.length===n) { yield rows; return }
  const choices = [hold]
  for (const h of [0,2]) {
    choices.push(eta(h))
    for (const word of words(rows.length)) choices.push(forward(h,...word))
  }
  for (const row of choices) yield* dags(n,[...rows,row])
}

let graphs=0, comparisons=0
const results = {}
for (const rows of dags(3)) {
  const plan = install(rows)
  ++graphs
  for (const w of words(4)) { // name 3 is absent
    const q = plan(w)
    for (const bare of [false,true]) for (let m=0; m<=15; ++m) for (let f=0; f<=5; ++f) {
      const actual = execute(rows,w,bare,m,f)
      assert.equal(predict(rows,q,bare,m,f),actual)
      const key = actual.split(' ')[0]
      results[key] = (results[key] ?? 0)+1
      ++comparisons
    }
  }
}

function check(rows,w,bare,m,f,expected) {
  assert.equal(execute(rows,w,bare,m,f),expected)
  assert.equal(predict(rows,install(rows)(w),bare,m,f),expected)
}

// Identical maximum and sum. The final depth is spent on the payload.
const order = [forward(3),forward(0)]
check(order,[0,1],false,3,4,OUT)
check(order,[1,0],false,3,4,'core 1')
// The alarm pays for the first relay, never its own unused body.
// Shielding by the trailing application exposes the deep metadata.
const calls = [forward(9),forward(3,0)]
check(calls,[1],true,2,4,OUT)
check(calls,[1],true,1,5,OUT)
check(calls,[1],true,2,5,HOOK)
check(calls,[1,1],true,4,5,OUT)
check(calls,[1,1],true,4,11,HOOK)
check([], [0],true,1,1,MISS)
check([eta(9)],[0],true,1,1,HOOK)
check([eta(9)],[0],false,2,9,OUT)
check([eta(9)],[0],false,2,10,'eta ')

// Never expand this trace explicitly. Only the final copy can see
// the bare constant, and the last metadata depth is still recorded.
const tower = Array.from({length:65},(_,i)=>i ? forward(i,i-1,i-1) : forward(9))
const big = install(tower)([64,0])
assert.equal(big.d,2n**65n)
assert.deepEqual(big.alarm,{at:big.d-1n,need:66})
assert.equal(big.last,9)
assert.equal(predict(tower,big,true,1000000,100),OUT)
console.log({graphs,comparisons,results,big})
