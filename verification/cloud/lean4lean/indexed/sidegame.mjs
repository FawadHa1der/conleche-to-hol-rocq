// SideGame controls. Compare a numerical observer with a syntax
// interpreter tracking the signal slope on the positive support.
import assert from 'node:assert/strict'
const M=['p',0],Y=['p',1],T=['p',2]
const num=n=>['c',n], add=(u,n)=>['s',u,n]
const join=(u,v)=>['m',u,v],gate=(u,v)=>['i',u,v]

function value([o,l,r],x) {
  if (o==='p') return x[l]
  if (o==='c') return l
  if (o==='s') return value(l,x)+r
  const v=value(r,x)
  return o==='i'&&!v?0:Math.max(v,value(l,x))
}

// Evaluate at (0,1,t) with t positive. First bit is positivity,
// second bit says that the value grows unboundedly with t.
function support([o,l,r]) {
  switch(o) {
    case 'p': return [0,1,3][l]
    case 'c': return Number(l>0)
    case 's': return support(l)|Number(r>0)
    case 'm': return support(l)|support(r)
    case 'i': return support(r)?support(l)|support(r):0
  }
}

function play(ask,d,r,offset=2) {
  const q=1+Math.max(d,r)
  const v=ask([0,1,q])
  const signal=v<=q+offset
  const pick=signal?[0,1,d]:[0,d,1]
  return {free:v<q,hit:ask(pick)<=d+2,signal}
}

const stats={levels:0,rounds:0,signal:0,hits:0,free:0,lowTie:0,highTie:0,largest:0}
function check(u) {
  ++stats.levels
  const f=x=>value(u,x)
  const free=(support(u)&2)===0
  for (const d of [1,2,3,4,5,7,13,16,64]) {
    // Direct anchor and a larger, unrelated row with that axis live.
    for (const a of [[0,d+1,0],[2,1,d+2]]) {
      const r=f(a)
      const hit=Math.min(f([0,1,d]),f([0,d,1]))<=d+2
      const qs=[]
      const got=play(x=>{qs.push(x);return f(x)},d,r)
      assert.equal(qs.length,2)
      assert.equal(got.free,free)
      assert.equal(got.hit,hit)
      const extra=f(qs[0])-qs[0][2]
      ++stats.rounds
      stats.free+=Number(got.free)
      stats.hits+=Number(got.hit)
      stats.signal+=Number(got.signal)
      stats.lowTie+=Number(extra===2)
      stats.highTie+=Number(extra===3)
      stats.largest=Math.max(stats.largest,qs[0][2])
    }
  }
}

const leaves=[M,Y,T,num(0),num(1),num(5),num(999)]
const trees=[...leaves]
for(const a of leaves) {
  trees.push(add(a,1))
  for(const b of leaves) trees.push(join(a,b),gate(a,b))
}
for(const a of trees) {
  check(a)
  check(add(a,1))
  for(const b of trees) {
    check(join(a,b))
    check(gate(a,b))
  }
}
for(const a of [0,1,2,3,4,7,39,513]) for(const b of [0,1,2,3,4,11,256]) {
  const base=join(add(Y,a),add(T,b))
  for(const f of [0,4,5,6,9,19,32768]) {
    check(gate(join(base,gate(num(f),T)),Y))
    check(join(gate(base,T),gate(num(f),Y)))
    check(join(gate(add(Y,a),Y),gate(num(f),T)))
  }
}

// The tie at q+2 matters in both directions. Altering this
// comparison by one can discard the only hit.
for(const [a,b,wrong] of [[3,2,1],[2,3,3]]) {
  const u=gate(join(add(Y,a),add(T,b)),Y), f=x=>value(u,x), r=f([0,3,0])
  assert.ok(play(f,2,r).hit)
  assert.ok(!play(f,2,r,wrong).hit)
}

// The anchor alone need not put q beyond d. Here r is zero
// because imax turns off when the signal vanishes. At d=2,
// q=r+1 chooses the outside row of cost 5 instead of the
// signal row of cost 4. Inspect the pair even though the
// anchor itself would mask this mistake in the full decision.
{
  const u=gate(add(Y,3),T), f=x=>value(u,x), r=f([0,3,0])
  const q=r+1, wrong=f([0,1,q])<=q+2 ? [0,1,2] : [0,2,1]
  assert.equal(r,0)
  assert.equal(f(wrong),5)
  assert.equal(f([0,1,2]),4)
  assert.deepEqual(play(f,2,r),{free:false,signal:true,hit:true})
}

// Revisit the two floors in lastprice.mjs. The observer picks
// the low signal winner, which the one-probe shortcut omitted.
for(const floor of [0,5]) {
  const u=join(gate(num(7),M),gate(join(join(add(Y,3),add(T,2)),gate(num(floor),T)),Y))
  const f=x=>value(u,x)
  assert.deepEqual(play(f,2,f([0,3,0])),{free:false,signal:true,hit:!floor})
}

// Local decision after the anchor answer 5. The rows needed
// to separate the two members of each pair are disjoint.
const s=x=>gate(x,Y)
const a=join(add(Y,2),add(T,3)),b=join(join(add(Y,2),add(T,2)),gate(add(Y,3),T))
const c=join(add(Y,2),num(5))
const pairs=[
  [s(a),s(join(a,gate(add(Y,3),T)))],
  [s(b),s(join(b,gate(num(5),T)))],
  [s(c),s(join(c,T))]
]
for (const [u,v] of pairs) {
  for(const w of [u,v]) {
    assert.equal(value(w,[0,0,0]),0)
    assert.equal(value(w,[0,3,0]),5)
  }
  const game=w=>{
    const {free,hit}=play(x=>value(w,x),2,5)
    return [free,hit]
  }
  assert.notDeepEqual(game(u),game(v))
}
const regions=[0,0,0]
for(let y=0;y<=96;y++) for(let t=0;t<=96;t++) {
  const x=[0,y,t]
  let hits=0
  pairs.forEach(([u,v],i)=>{
    if(value(u,x)!==value(v,x)) {
      ++hits
      ++regions[i]
      assert.ok([t<y,y<=t&&t<=2,y<t&&5<t][i])
    }
  })
  assert.ok(hits<=1)
}
console.log({stats,regions})
if(process.argv.includes('--check')) {
  assert.deepEqual(stats,{levels:26488,rounds:476784,signal:460858,hits:259336,
    free:278712,lowTie:2392,highTie:2318,largest:32769})
  assert.deepEqual(regions,[4560,2,4368])
}
