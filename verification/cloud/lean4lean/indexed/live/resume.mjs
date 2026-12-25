// Independent finite model of the forwarding prefix. The empty word emits
// a continuation state, so no arbitrary LeanPort evaluation is assumed.
// Special instructions below model a terminal, a missing head, and eta.
import assert from 'node:assert/strict'

const native = i => i === 0 || i === 2
const call = (i,t) => ['app', 'c'+i, t]
const wrap = (w,t) => w.reduceRight((x,i)=>call(i,x),t)
const eta = ['lam',['app',1,0]]
const bare = x => x === 'constant'
const timeout = 'out'
const hook = 'callback'

// Substitution under a binder. Leaves are de Bruijn indices or constants.
function map(t,k,f) {
  if (typeof t === 'number') return f(t,k)
  if (!Array.isArray(t)) return t
  if (t[0] === 'lam') return ['lam',map(t[1],k+1,f)]
  return ['app',map(t[1],k,f),map(t[2],k,f)]
}
function beta(t,x) {
  return map(t,0,(i,k)=>i<k ? i : i>k ? i-1 :
    map(x,0,(j,c)=>j<c ? j : j+k))
}

// One call per round, then a pending beta in the next round.
function step(rows,w,x,m,f,p) {
  while (m>0) {
    if (!w.length) return ['resume',x,m,f,p]
    if (f < (p ? 2 : 1)) return timeout
    const [i,...tail] = w, row = rows[i]
    if (row === undefined) return 'missing'
    if (native(i) && bare(wrap(tail,x))) return hook
    if (row === 'hold') return wrap(w,x)
    if (row === 'eta') return m>1 ? beta(eta,wrap(tail,x)) : timeout
    w = row.concat(tail)
    --m
    p = true
  }
  return timeout
}

// Build summaries bottom up using BigInt. Callback positions are meaningful
// only if the rightmost call sees the bare constant. Include eta itself.
function install(rows) {
  const cache = []
  function scan(word) {
    let count = 0n
    for (let j=0; j<word.length; ++j) {
      const i = word[j], q = cache[i]
      if (!q) return {count,rest:word.slice(j)}
      const alarm = j+1 === word.length && q.alarm != null ? count+q.alarm : undefined
      count += q.count
      if (q.rest.length || alarm != null)
        return {count,rest:q.rest.concat(word.slice(j+1)),alarm}
    }
    return {count,rest:[]}
  }
  rows.forEach((row,i)=>{
    const q = Array.isArray(row) ? scan(row) : {count:0n,rest:[i]}
    if (Array.isArray(row)) {
      q.count++
      if (q.alarm != null) q.alarm++
    }
    if (native(i)) q.alarm = 0n
    cache.push(q)
  })
  return scan
}

function jump(rows,{count:d,rest:r,alarm},x,m,f,p) {
  const enough = i => f >= (p || i>0n ? 2 : 1)
  if (bare(x) && alarm != null)
    return alarm < m && enough(alarm) ? hook : timeout
  if (d>=m || (d>0n && !enough(d-1n))) return timeout
  if (!r.length) return ['resume',x,m-Number(d),f,p || d>0n]
  if (!enough(d)) return timeout
  const [i,...tail] = r
  if (rows[i] === undefined) return 'missing'
  if (rows[i] === 'hold') return wrap(r,x)
  assert.equal(rows[i],'eta')
  if (d+1n>=m) return timeout
  // Lift the argument only. This also checks that bound indices are spared.
  const lifted = map(x,0,(j,c)=>j<c ? j : j+1)
  return ['lam',['app',wrap(tail,lifted),0]]
}

function* words(n) {
  yield []
  for (let i=0; i<n; ++i) {
    yield [i]
    for (let j=0; j<n; ++j) yield [i,j]
  }
}
function* tables(n,rows=[]) {
  if (rows.length===n) yield rows
  else for (const row of ['eta','hold',...words(rows.length)])
    yield* tables(n,[...rows,row])
}

let graphs=0, comparisons=0
for (const rows of tables(3)) {
  const scan = install(rows)
  ++graphs
  for (const w of words(4)) {
    const summary = scan(w)
    for (const x of ['constant',0,['lam',['app',0,1]]])
      for (let m=0; m<=8; ++m) for (const f of [0,1,2]) for (const p of [false,true]) {
        assert.deepEqual(jump(rows,summary,x,m,f,p),step(rows,w,x,m,f,p))
        ++comparisons
      }
  }
}

const large = Array.from({length:65},(_,i)=>i ? [i-1,i-1] : [])
const summary = install(large)([64,0])
assert.equal(summary.count,2n**65n)
assert.equal(summary.alarm,2n**65n-1n)
assert.equal(jump(large,summary,'constant',1000000,2,false),timeout)
console.log({graphs,comparisons,large:summary})
