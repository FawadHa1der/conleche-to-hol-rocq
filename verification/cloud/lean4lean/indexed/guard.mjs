// Numerical checks independent of the Rocq evaluator and marker.mjs.
// The batch uses t=0 on the all-marker face. The high-signal version
// separately tests the originally proposed repair.
import assert from 'node:assert/strict'

const seq = n => Array.from({length:n}, (_,i) => i)
const imax = (x,y) => y===0 ? 0 : Math.max(x,y)
const bump = (xs,z) => xs.reduce((a,b) => Math.max(a,imax(a+1,b)),z)
const peak = xs => Math.max(0,...xs)
const ref = xs => imax(1+bump(xs,peak(xs)), peak(xs))
const support = xs => xs.reduce((m,x,i) => x ? m | 1<<i : m,0)
const bits = (n,w) => seq(n).filter(i => (w>>i)&1)
const masks = n => seq(1<<n).map(w => bits(n,w))
const stats = {splits:0,rows:0,above:0,ties:0,minima:0,repairs:0,guardHits:0}

// Evaluate mark on every support, then take prefix and suffix maxima
// to evaluate the edit omitting one support at a time.
function edits(xs,all) {
  const top=peak(xs)
  const mark=all.map(on => on.reduce((p,i) => imax(p+1,xs[i]),top+1))
  const skip=[]
  let p=bump(xs,top), q=0
  for (let i=0;i<mark.length;i++) {
    skip[i]=p
    p=Math.max(p,mark[i])
  }
  for (let i=mark.length-1;i>=0;i--) {
    skip[i]=Math.max(skip[i],q)
    q=Math.max(q,mark[i])
  }
  const other=xs.map((_,i) => 1+bump(xs,peak(xs.filter((_,j) => i!==j))))
  return (w,i) => imax(Math.max(skip[w],other[i]),top)
}

function score(h,k) {
  const a=2**h-1, b=2**k-1
  return a*b+h*(a-1)*b+k*(b+1)*a+h*(2**(h-1)-1)+1
}

function model(h,k) {
  const n=h+k+1, b=n+1, all=masks(n), local=masks(h)
  const guard=seq(n).map(i => Number(i<h))
  const batch=new Map([['guard',guard]])
  const winners=[]
  for (const [outer,pool] of [[false,local],[true,all]]) {
    for (const [w,on] of pool.entries()) {
      if (on.filter(i => i<h).length===h) continue
      if (outer && !on.some(i => i>=h && i<n-1)) continue
      for (const i of on) {
        const xs=seq(n).map(j => (w>>j)&1)
        xs[i]=b-on.length
        const key=w+':'+i
        winners.push({key,outer,w,i})
        batch.set(key,xs)
      }
    }
  }
  assert.equal(batch.size,1+winners.length)
  assert.equal(batch.size,score(h,k))
  function evaluate(xs) {
    const m=xs.slice(0,h), o=peak(xs.slice(h,n-1))
    const R=ref(xs), L=ref(m), high=m.reduce(imax,b+1)
    const drop=Math.max(imax(R,o),L)
    const u=Math.max(drop,high)
    const v=Math.max(b,u,m.reduce(imax,xs[n-1]))
    return {m,o,R,L,high,drop,u,v}
  }
  return {n,b,all,local,guard,batch,winners,evaluate}
}

function cube(n,alphabet,visit) {
  for (let j=0;j<alphabet.length**n;j++) {
    let a=j
    const xs=[]
    for (let i=0;i<n;i++) {
      xs.push(alphabet[a%alphabet.length])
      a=Math.floor(a/alphabet.length)
    }
    visit(xs)
  }
}

function test(h,k) {
  ++stats.splits
  const {n,b,all,local,guard,batch,winners,evaluate}=model(h,k)
  function visit(xs,focus) {
    ++stats.rows
    const {m,o,R,L,high,drop,u,v}=evaluate(xs)
    assert.ok(u>b || v<=b)
    const outer=edits(xs,all), inner=edits(m,local)
    let seen
    assert.equal(drop!==u,m.every(Boolean) && drop<=b)
    if (drop!==u) {
      ++stats.guardHits
      assert.ok(m.every(Boolean) && drop<u)
      seen='guard'
    }
    for (const {key,outer:isOuter,w,i} of winners) {
      const y=isOuter ? Math.max(imax(outer(w,i),o),high,L)
                      : Math.max(imax(R,o),high,inner(w,i))
      if (y===u) continue
      assert.equal(seen,undefined)
      assert.equal(y,u-1)
      seen=key
    }
    if (focus!==undefined) {
      assert.equal(seen,focus)
      assert.equal(u,b+1)
      assert.equal(v,b+1)
      assert.ok(focus!=='guard' || drop<=b)
      ++stats.repairs
    }
    if (v<=b) return
    ++stats.above
    // Project every point above the cut onto a smaller batch point.
    // This test includes ties and covers every monotone candidate on
    // the sampled box. A crossing remains a crossing after projection.
    let witness=guard
    if (m.includes(0)) {
      const active=o ? xs : m, top=peak(active)
      if (active.indexOf(top)!==active.lastIndexOf(top)) ++stats.ties
      witness=batch.get(support(active)+':'+active.indexOf(top))
    }
    assert.ok(witness && witness.every((x,i) => x<=xs[i]))
    assert.ok(evaluate(witness).v>b)
  }
  // Each batch point is itself minimal above the cut.
  for (const [key,xs] of batch) {
    visit(xs,key)
    for (const i of bits(n,support(xs))) {
      const ys=xs.slice()
      --ys[i]
      assert.equal(evaluate(ys).v,b)
    }
    ++stats.minima
  }
  for (const t of [b+1,1000]) {
    const ray=guard.slice()
    ray[n-1]=t
    visit(ray,t===b+1 ? 'guard' : undefined)
    const {u,v,drop}=evaluate(ray)
    assert.deepEqual([u,v,drop],[b+1,t,h+2])
  }
  cube(n,n<=5 ? seq(b+2) : [0,1,b+1],xs => visit(xs))
}

for (let n=2;n<=8;n++) for (let h=1;h<n;h++) test(h,n-1-h)
assert.equal(score(9,7),1107979)
console.log(stats)

// Exhaust every ordered expression of <=7 syntax nodes in three variables.
// Test the witness batch even for non-dominated terms. This decides only
// the numerical crossing here. The collapse equivalence needs more.
function syntax() {
  const terms=[[],[() => 0, xs => xs[0], xs => xs[1], xs => xs[2]]]
  for (let n=2;n<=7;n++) {
    const here=terms[n-1].map(a => xs => a(xs)+1)
    for (let i=1;i<n-1;i++) {
      for (const a of terms[i]) for (const b of terms[n-1-i]) {
        here.push(xs => Math.max(a(xs),b(xs)), xs => imax(a(xs),b(xs)))
      }
    }
    terms.push(here)
  }
  const rows=[]
  cube(3,seq(6),xs => rows.push(xs))
  const levels=terms.flat()
  const count={terms:levels.length,tests:0,cross:0,dominated:0,escape:0,signal:0}
  for (const h of [1,2]) {
    const {b,batch,evaluate}=model(h,2-h)
    const vals=rows.map(evaluate), probes=Array.from(batch.values())
    const ray=h===1 ? [1,0,31] : [1,1,31]
    for (const f of levels) {
      ++count.tests
      const cheap=f(ray)<31
      let cross=false, dominated=true, signal=false
      for (let i=0;i<rows.length;i++) {
        const xs=rows[i], y=f(xs)
        if (vals[i].v>b && y<=b) cross=true
        if (y>vals[i].u) dominated=false
        if (!vals[i].o && y!==f([xs[0],xs[1],0])) signal=true
      }
      assert.equal(cross,probes.some(p => f(p)<=b))
      // If the signal affects the outside-zero face, does the
      // all-marker ray still permit a gap at t=31?
      assert.equal(signal,!cheap)
      count.cross+=Number(cross)
      count.dominated+=Number(dominated)
      count.escape+=Number(cheap)
      count.signal+=Number(signal)
    }
  }
  return count
}
const counts=syntax()
console.log(counts)

if (process.argv.includes('--check')) {
  assert.deepEqual(stats,{splits:28,rows:208874,above:204179,ties:40361,
    minima:7392,repairs:7420,guardHits:896})
  assert.deepEqual(counts,{terms:22140,tests:44280,cross:44248,
    dominated:12685,escape:20644,signal:23636})
}
