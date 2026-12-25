// Finite experiment for the one-marker conjecture beyond width four.
// Hash-cons zero, parameter, add, max and imax into one evaluation DAG.
// Two orientations exchange coordinates 1 and 2. Any further outside
// coordinates stay fixed. This script reads no proof or generated data.
import assert from 'node:assert/strict'

function trial(k) {
  const U=k+2, b=U+1, c=b+1, H=c+2
  const M=0,Y=1,Z=2,T=k+1
  const indices=Array.from({length:U},(_,i)=>i)
  const nodes=[], cache=new Map(), depth=[]
  function make(op,l=0,r=0) {
    const tag=[op,l,r].join('/')
    if (cache.has(tag)) return cache.get(tag)
    const id=nodes.length
    nodes.push([op,l,r])
    cache.set(tag,id)
    depth[id]=op<=1 ? 0 : op===2 ? depth[l]+r : Math.max(depth[l],depth[r])
    return id
  }
  const zero=make(0), param=i=>make(1,i)
  const add=(i,n)=>make(2,i,n), max=(x,y)=>make(3,x,y), gate=(x,i)=>make(4,x,param(i))
  const join=xs=>xs.reduce(max,zero)
  // Retain M alone and every face that omits Y and uses a different
  // outside coordinate. Put T first to hide partial gates on Y alone.
  const supports=[]
  for(let mask=1; mask<2**U; mask++) {
    const s=indices.filter(i=>mask&(1<<i))
    if (s.includes(Y) || (mask!==1 && !s.some(i=>i>=Z && i<T))) continue
    supports.push(s.reverse())
  }
  const key=(s,i)=>s.join(',')+'/'+i
  const marker=key([Z,M],M), singleton=key([Z],Z), pulse=key([T,Z],Z)
  function level({win='',raised=0,free=false,m=b,z=c,tz=c}={}) {
    const parts=[add(zero,raised),gate(add(param(Y),c),Y),free?zero:gate(param(T),M)]
    for(const s of supports) {
      const costs=s.map(i=>add(param(i),s.length+1-Number(win===key(s,i))))
      if(s.length===1 && s[0]===M) costs.push(add(zero,m))
      if(s.length===1 && s[0]===Z) costs.push(add(zero,z))
      if(s.length===2 && s[0]===T && s[1]===Z) costs.push(add(zero,tz))
      parts.push(s.reduce(gate,join(costs)))
    }
    for(const i of indices) if(i!==Y && i!==T)
      parts.push(gate(gate(add(join([Y,T,i].map(param)),c),Y),i))
    const id=join(parts)
    assert.equal(depth[id],c)
    return id
  }
  const base=level(), pairs=[]
  for(const s of supports) for(const i of s)
    pairs.push([key(s,i),level({win:key(s,i)}),base])
  pairs.push(['zero',level({win:marker}),level({win:marker,raised:1})])
  pairs.push(['price',level({win:marker}),level({win:marker,m:c})])
  pairs.push(['low Z',level({win:singleton,m:c,z:b}),level({win:singleton,m:c})])
  pairs.push(['free M',level({free:true}),base])
  pairs.push(['low TZ',level({win:pulse,z:0,m:c,tz:b}),level({win:pulse,z:0,m:c})])
  assert.equal(pairs.length,(k+1)*2**k+2)
  const v=new Uint16Array(U), a=new Uint16Array(nodes.length)
  const code=Uint32Array.from(nodes.flat())
  const tests=Uint32Array.from(pairs.flatMap(([,p,q])=>[p,q]))
  const reached=new Uint32Array(tests.length), examples=new Uint32Array(pairs.length)
  const ext=U-2
  const radius=H+1, size=radius**U, full=(1<<(c+1))-1
  // Enumeration order has M as the least significant digit.
  const loss=new Uint16Array(size)
  let permitted=0, most=0
  for(let n=0;n<size;n++) {
    let w=n,peak=0,weight=0,active=false
    for(let i=0;i<U;i++) {
      const value=v[i]=w%radius
      w=Math.floor(w/radius)
      peak=Math.max(peak,value)
      if(value>0) { weight++; if(i>=1 && i<=ext) active=true }
    }
    for(let p=0,j=0;p<code.length;p+=3,j++) {
      const l=code[p+1],r=code[p+2]
      switch(code[p]) {
        case 0: a[j]=0; break
        case 1: a[j]=v[l]; break
        case 2: a[j]=a[l]+r; break
        case 3: a[j]=Math.max(a[l],a[r]); break
        case 4: a[j]=a[r] ? Math.max(a[l],a[r]) : 0; break
      }
    }
    const out=Math.max(b, v[M]?Math.max(v[M]+2,c,v[T]):0, active?peak+weight+1:0)
    let changed=-1, lost=0
    for(let j=0;j<tests.length;j+=2) {
      const left=a[tests[j]],right=a[tests[j+1]]
      if(left!==right) {
        if(changed>=0) throw Error(JSON.stringify({k,v:[...v],both:[pairs[changed][0],pairs[j/2][0]]}))
        changed=j/2
        examples[changed]++
      }
      if(left!==a[base] || right!==a[base]) lost++
      for(let r=left;r<=c && r<out;r++) reached[j]|=1<<r
      for(let r=right;r<=c && r<out;r++) reached[j+1]|=1<<r
      if(n===radius && (left!==c+1 || right!==c+1)) throw Error('Y line at zero')
    }
    if(v[M] && (active || v[T]<=Math.max(c,v[M]+2))) continue
    permitted++
    const swap=n+(v[Z]-v[Y])*(radius-radius**2)
    loss[n]=lost
    if(swap<=n) {
      most=Math.max(most,lost+loss[swap])
      if(most>2) throw Error(JSON.stringify({k,v:[...v],lost,opposite:loss[swap]}))
    }
  }
  // Higher cuts are handled by the free Y line in the candidate.
  for(let j=0;j<pairs.length;j++) {
    assert.ok(examples[j]>0,pairs[j][0])
    assert.equal(reached[2*j],full,'positive '+pairs[j][0])
    assert.notEqual(reached[2*j+1],full,'negative '+pairs[j][0])
  }
  console.log(JSON.stringify({k,U,H,pairs:pairs.length,rows:size,permitted,most,nodes:nodes.length}))
}
for(const k of [2,3,4]) trial(k)
