// Independent finite controls for the two depth boundaries.
// Coordinates run from low to high mask bits, followed by the signal at U-1.
import assert from 'node:assert/strict'
const imax = (x,y) => y === 0 ? 0 : Math.max(x,y)
const seq = n => Array.from({length:n}, (_,i) => i)
const bits = xs => xs.reduce((n,x,i) => n | ((x>0)<<i), 0)
const price = xs => Math.max(...xs) ? Math.max(...xs)+xs.filter(Boolean).length+1 : 0

// Evaluate the actual bump, mark, omit and competitor expressions. Share
// only the common subexpressions of the many deletions at a single point.
function prices(xs) {
  const peak = Math.max(...xs)
  const bump = z => xs.reduce((y,x) => Math.max(y,imax(y+1,x)),z)
  const base = bump(peak)
  const ref = imax(base+1,peak)
  assert.equal(ref, price(xs))
  const marks = seq(2**xs.length).map(w =>
    xs.reduce((y,x,i) => w>>i&1 ? imax(y+1,x) : y,peak+1))
  const left = [base], right = [base]
  for (let i=0; i<marks.length; ++i) {
    left.push(Math.max(left[i],marks[i]))
    right.push(Math.max(right[i],marks[marks.length-1-i]))
  }
  const rival = xs.map((_,i) => 1+bump(Math.max(0,...xs.filter((_,j) => i!==j))))
  const mask = bits(xs), unique = xs.filter(x => x===peak).length===1
  return {ref, edit(w,i) {
    const omit = Math.max(left[w],right[marks.length-1-w])
    const value = imax(Math.max(omit,rival[i]),peak)
    assert.equal(value,ref-Number(mask===w && unique && xs[i]===peak))
    return value
  }}
}

function test(h,k) {
  const U=h+k+1, b=U+1, c=b+1, a=2**h-1, z=2**k-1
  const ordinary=[], high=[]
  for (const d of [h,U]) for (let w=1;w<2**d;++w) {
    if (d===U && !(w>>h & z)) continue
    for (const i of seq(d)) if (w>>i&1) {
      high.push({d,w,i})
      if ((w&a)!==a) ordinary.push({d,w,i})
    }
  }
  assert.equal(ordinary.length,a*z+h*(a-1)*z+k*(z+1)*a+h*(2**(h-1)-1))
  assert.equal(high.length,U*2**(U-1)-(h+1)*2**h+h*2**(h-1))

  // Keep each cut, even when the preceding one failed.
  const size=4+ordinary.length+high.length
  const hits=seq(size*2).map(()=>Array(c+3).fill(false))
  const escape=hits.map(()=>false)
  const seen=seq(size).map(()=>false)
  let rows=0, overshoot=0, badFloors=0
  function visit(xs) {
    ++rows
    const markers=xs.slice(0,h), o=Math.max(0,...xs.slice(h,h+k)), signal=xs[U-1]
    const gate = n => markers.reduce(imax,n)
    const all=prices(xs), part=prices(markers)
    const compose = (x,y) => Math.max(imax(x,o),y)
    const drop=compose(all.ref,part.ref)
    const wire=gate(signal), floor=gate(xs[0]+b)
    const wall=Math.max(drop,floor), ref=Math.max(drop,wire)
    const out=Math.max(b,ref,gate(c))
    const fixed=Math.max(drop,gate(c))
    assert.equal(wall,Math.max(fixed,floor))
    if (wall>fixed) ++overshoot
    if (out>b && Math.max(drop,gate(b))<=b && Math.max(drop,gate(xs[0]+b-1))<=b
        && Math.max(drop,gate(signal+b))<=b) ++badFloors
    const data=[]
    for (const [base,extra,labels,lvl] of [[wall,floor,ordinary,b],[ref,wire,high,c]]) {
      let differences=0
      data.push(base)
      function record(u) {
        assert(u<=base && (base===0 || u>0))
        if (u!==base) {
          if (out>lvl && u<=lvl) seen[data.length]=true
          ++differences
        }
        data.push(u)
      }
      record(drop)
      for (const {d,w,i} of labels) {
        const edited=d===U ? compose(all.edit(w,i),part.ref) : compose(all.ref,part.edit(w,i))
        record(Math.max(extra,edited))
      }
      assert(differences<=1)
    }
    for (let i=0;i<2*size;++i) {
      const u=i<size ? data[i] : Math.max(1,data[i-size])
      for (let j=u;j<Math.min(out,c+3);++j) hits[i][j]=true
      if (u+c<out) escape[i]=true
    }
  }
  // Exhaust small cubes, then probe every nonempty support and every
  // active coordinate as a potential unique maximum.
  if (U<=4) for (let q=0;q<(c+2)**U;++q)
    visit(seq(U).map(i=>Math.floor(q/(c+2)**i)%(c+2)))
  else {
    visit(seq(U).map(()=>0))
    for (let w=1;w<2**U;++w) for (const i of seq(U)) if (w>>i&1)
      for (let p=1;p<=c+3;++p) visit(seq(U).map(j=>i===j?p:w>>j&1))
  }
  visit(seq(U).map(i=>i<h ? 1 : i===U-1 ? 2*c+1 : 0))
  const split=ordinary.length+2
  for (const i of seq(size)) {
    if (i!==0 && i!==split) assert(seen[i])
    if (i<split) assert(escape[i])
    const firstMiss = i===0 ? b : i===split ? c : c+3
    for (let r=0;r<=c+3;++r) {
      assert.equal(hits[i].slice(0,r).every(Boolean),r<=firstMiss)
      assert.equal(hits[i+size].slice(0,r).every(Boolean),r===0)
    }
  }
  assert(hits[0][c] && overshoot && badFloors)
  return {h,k,rows,ordinary:ordinary.length,high:high.length,overshoot,badFloors}
}

const results=[]
for (let U=2;U<=6;++U) for (let h=1;h<U;++h) results.push(test(h,U-h-1))
if (process.argv.includes('--check')) {
  const sum = key => results.reduce((n,r)=>n+r[key],0)
  const counts={worlds:results.length,...Object.fromEntries(
    ['rows','ordinary','high','overshoot','badFloors'].map(k=>[k,sum(k)]))}
  assert.deepEqual(counts,{worlds:15,rows:26794,ordinary:740,high:1089,overshoot:3078,badFloors:268})
  console.log(counts)
} else console.log(JSON.stringify(results,null,2))
