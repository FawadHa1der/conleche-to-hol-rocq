// Independent integer controls for the deep splits. Enumerate supports
// directly at small widths and compare with the fixed-width difference
// formula. Then search all splits with exact BigInt arithmetic.
import assert from 'node:assert/strict'
const pow=n=>2n**BigInt(n)
function pop(i) { return i ? 1+pop(i&(i-1)) : 0 }
function support(h,k) {
  const markers=(1<<h)-1, outside=((1<<k)-1)<<h
  let count=3
  for(let m=0;m<1<<(h+k+1);m++) {
    const y=m&outside, x=m&markers
    if(!y) {
      if(m===x) count+=pop(x)
    } else if(x!==markers||y!==outside) {
      count+=pop(m)+Number(x!==markers&&y!==outside)
    }
  }
  return BigInt(count)
}
function costs(h,k) {
  const s=h+k
  if(h===0) return [BigInt(s+1),BigInt(s+1)]
  const a=pow(h)-1n,b=pow(k)-1n
  const tree=a*b+BigInt(h)*(a-1n)*b+BigInt(k)*(b+1n)*a+BigInt(h)*(pow(h-1)-1n)+2n
  let fixed
  if(!k) fixed=h===1?3n:tree
  else if(k===1) fixed=tree+BigInt(h+2)
  else fixed=BigInt(s+3)*pow(s)+6n-BigInt(2*s)-BigInt(h+10)*pow(h-1)-2n*pow(k)
  return [fixed,tree]
}
const rate=h=>BigInt(h+12)*pow(h-1)
let splits=0,enumerated=0,peaks=0
const ties=[],sharp=[]
for(let s=3;s<=256;s++) {
  let max=-1n,at=[]
  const predicted=[]
  for(let h=0;h<=s;h++) {
    const k=s-h,[f,t]=costs(h,k)
    if(s<=15 && h && k>=2) {
      assert.equal(support(h,k),f)
      enumerated++
    }
    if(h && k>=2 && (h===1||rate(h-1)<=pow(k+1)) && pow(k)<=rate(h)) predicted.push(h)
    if(f>max) { at=[]; max=f }
    if(f===max) at.push(h)
    assert.ok(f>=t && 81n*f<=209n*t)
    if(81n*f===209n*t) sharp.push([h,k])
    assert.equal(f>2n*t,h===1&&k>=2)
    splits++
  }
  assert.deepEqual(at,predicted)
  peaks+=at.length
  if(at.length>1) ties.push({width:s+1,markers:at,cost:String(max)})
}
assert.deepEqual(sharp,[[1,4]])
// A tempting extension through k=1 drops a necessary observation.
assert.equal(support(1,1),7n)
assert.equal(costs(1,1)[0],8n)
console.log(JSON.stringify({splits,enumerated,peaks,ties,sharp}))
