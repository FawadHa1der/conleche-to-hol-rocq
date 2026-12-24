// Independent finite controls for FlatCost and FlatFixed.
// Run with node flat.mjs --check. No generated code or Rocq imports.
import assert from 'node:assert/strict'

const range=n=>Array.from({length:n},(_,i)=>i)
const im=(a,b)=>b ? Math.max(a,b) : 0
const peak=xs=>Math.max(0,...xs)
function price(xs) {
  const count=xs.filter(Boolean).length
  return count ? peak(xs)+count+1 : 0
}
const maximum=(u,v)=>x=>Math.max(u(x),v(x))
const guarded=(u,v)=>x=>im(u(x),v(x))
const offset=(u,n)=>x=>u(x)+n
const zero=()=>0
const join=us=>us.reduce(maximum,zero)
let seed=0x72d1fea8
function pick(n) {
  seed=(Math.imul(seed,1664525)+1013904223)>>>0
  return Math.floor(seed*n/2**32)
}
const stats={splits:0,ceilings:0,levels:0,positive:0,grids:0,trees:0,lists:0,capped:0}

// Exact optimization for a *finite* sample and probe grid, independent
// of the two proposed strategies. Adaptive probes induce partitions
// of the remaining levels. A fixed list must cover every opposite pair.
function optimize(rows,labels) {
  const N=labels.length
  assert.ok(N<30)
  const full=(1<<N)-1
  const yes=labels.reduce((m,t,i)=>t ? m|(1<<i) : m,0)
  const partitions=new Map()
  for (const row of rows) {
    const byValue=new Map()
    row.forEach((v,i)=>byValue.set(v,(byValue.get(v)??0)|(1<<i)))
    const blocks=[...byValue.values()]
    partitions.set(blocks.join(),blocks)
  }
  const queries=[...partitions.values()]
  const cache=new Map()
  function tree(m) {
    if (!(m&yes) || !(m&~yes)) return 0
    if (cache.has(m)) return cache.get(m)
    let best=Infinity
    for (const query of queries) {
      if (query.some(block=>(block&m)===m)) continue
      best=Math.min(best,1+peak(query.map(block=>tree(m&block))))
    }
    cache.set(m,best)
    return best
  }
  const pairs=[]
  labels.forEach((t,i)=>labels.forEach((s,j)=>{
    if (t&&!s) pairs.push((1<<i)|(1<<j))
  }))
  const cuts=queries.map(query=>pairs.reduce((m,p,i)=>
    query.some(block=>(block&p)===p) ? m : m|(1n<<BigInt(i)),0n))
  const costs=new Map()
  function cover(m) {
    if (!m) return 0
    if (costs.has(m)) return costs.get(m)
    let best=Infinity
    for (const cut of cuts) if (cut&(m&-m)) best=Math.min(best,1+cover(m&~cut))
    costs.set(m,best)
    return best
  }
  return [tree(full),cover((1n<<BigInt(pairs.length))-1n)]
}

function check(h,k) {
  ++stats.splits
  const d=h+k, U=d+1, b=U+1, c=U+2, slots=range(U), ordinary=range(d)
  const markers=range(h), outside=range(k).map(i=>h+i)
  const unit=i=>slots.map(j=>Number(i===j))
  const origin=unit(-1)
  const line=(j,q)=>slots.map(i=>i===d ? q : Number(j===k ? i<h : i===h+j))
  const budget=U+Number(h>1 && k>0)
  function adaptive(u,q=c) {
    let count=0
    const ask=x=>{ ++count; return u(x) }
    const off=i=>ask(unit(i))===0
    const free=j=>ask(line(j,q))<q
    function decide() {
      if (!h) return slots.some(off)
      if (!k) return free(k) ? ask(origin)===0 : ordinary.some(off)
      if (!off(d)) return ordinary.some(off)
      return (h>1 && markers.some(off)) || range(k+1).some(free)
    }
    const answer=decide()
    assert.ok(count<=budget)
    return answer
  }
  function fixed(D) {
    if (!h) return u=>slots.map(i=>u(unit(i))).includes(0)
    const points=ordinary.map(unit).concat(range(k+1).map(j=>line(j,D+2)))
    if (D) points.push(origin)
    return u=>{
      const a=points.map(x=>u(x))
      return (!D || !a.at(-1)) &&
        (a.slice(0,d).includes(0)||a.slice(d,d+k+1).some(v=>v<D+2))
    }
  }

  // Direct evaluation of the public output and search for every cut
  // through c plus a concrete gap. Include simultaneous tall coordinates.
  const grid=[]
  function build(x) {
    if (x.length<U) {
      for (const v of [...range(c+2),2**18]) build([...x,v])
      return
    }
    const m=x.slice(0,h)
    const v=Math.max(b,price(m),im(price(x),peak(x.slice(h,d))),m.reduce(im,c),m.reduce(im,x[d]))
    grid.push({x,v})
  }
  build([])
  stats.grids+=grid.length
  function oracle(u) {
    let hits=0, escape=false
    const full=(1<<(c+1))-1
    for (const {x,v} of grid) {
      const a=u(x), end=Math.min(v,c+1)
      if (a<end) hits|=(1<<end)-(1<<a)
      if (v>a+c) escape=true
      if (escape && hits===full) return true
    }
    return false
  }

  const variable=i=>x=>x[i]
  const all=slots.map(variable), base=ordinary.map(variable), signal=variable(d)
  const loud=join(all), normal=join(base)
  const examples=[loud,...ordinary.map(i=>guarded(loud,join(all.filter((_,j)=>i!==j)))),
    maximum(normal,guarded(signal,k ? join(base.filter((_,j)=>j!==h)) : zero))]
  if (h) {
    const gates=[...outside.map(i=>guarded(signal,variable(i))),markers.map(variable).reduce(guarded,signal)]
    const quiet=maximum(normal,join(gates))
    examples.push(quiet,...markers.map(i=>guarded(quiet,join(base.filter((_,j)=>j!==i)))),
      ...gates.map((_,i)=>maximum(normal,join(gates.filter((_,j)=>j!==i)))))
  }

  function random(D,t) {
    if (!t) return pick(4) ? variable(pick(U)) : zero
    if (D && pick(5)===1) {
      const n=1+pick(D)
      return offset(random(D-n,t-1),n)
    }
    return (pick(2) ? maximum : guarded)(random(D,t-1),random(D,t-1))
  }
  for (let D=0;D<=U;++D) {
    ++stats.ceilings
    const charge=h ? U+k+Number(D>0) : U
    const batch=fixed(D)
    const height=h ? D+2 : 1
    // Try the same adaptive tree at the least allowable height.
    // Its general count proof uses U+2, so this is a separate test.
    const atCap=u=>x=>{
      assert.ok(peak(x)<=height)
      return u(x)
    }
    const family=D && h ? examples.concat(normal,maximum(normal,offset(zero,1))) : examples
    function verify(u) {
      const answer=oracle(u)
      assert.equal(adaptive(u),answer)
      assert.equal(adaptive(atCap(u),height),answer)
      assert.equal(batch(atCap(u)),answer)
      ++stats.levels
      if (answer) ++stats.positive
      return answer
    }
    const labels=family.map(verify)
    if (D<=1) {
      const rows=grid.map(({x})=>family.map(u=>u(x)))
      assert.deepEqual(optimize(rows,labels),[budget,charge])
      ++stats.trees
      ++stats.lists
    }
    const clipped=grid.filter(({x})=>peak(x)<=height)
    assert.deepEqual(optimize(clipped.map(({x})=>family.map(u=>u(x))),labels),[budget,charge])
    ++stats.capped
    for (let i=0;i<64;++i) verify(random(D,4))
    if (h) {
      // Height D+1 can hide every constant line. The price at its
      // base attains D+1, while the origin and every cut still pass.
      const ceiling=guarded(offset(normal,D),normal)
      assert.ok(verify(ceiling))
      assert.ok(ordinary.every(i=>ceiling(unit(i))>0))
      assert.ok(range(k+1).every(j=>ceiling(line(j,D+1))===D+1))
    }
  }
}

for (let U=1;U<=4;++U) for (let h=0;h<U;++h) check(h,U-h-1)
console.log(JSON.stringify(stats))
if (process.argv.includes('--check')) {
  assert.deepEqual(stats,{
    splits:10,ceilings:40,levels:2912,positive:924,grids:27884,trees:20,lists:20,capped:40
  })
}
