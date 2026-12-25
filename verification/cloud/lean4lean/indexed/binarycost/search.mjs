// Independent forward search on shifted prices. A register of score x
// stores x+1. Start with 2, pay one to increment, or two for a sum.
// Run with node binarycost/search.mjs from indexed.
import assert from 'node:assert/strict'

function ceiling(high,cost) {
  // An increment is most useful before all doublings. Two increments
  // never beat one doubling once the maximum shifted price is at least 2.
  return (high+cost%2)*2**Math.floor(cost/2)
}

function search(target,cost) {
  let seen=0
  const prices=[2], words=[[]]
  function extend(remaining) {
    seen++
    const high=prices.at(-1)
    if (high===target) return true
    if (remaining===0 || ceiling(high,remaining)<target) return false
    // Iterate distinct prices in increasing order along each path.
    // A sum can skip the previous maximum. Allow all parent pairs.
    if (remaining>=2) {
      const left=remaining-2
      for(let i=prices.length-1;i>=0;--i) {
        if (2*prices[i]<=high || ceiling(2*prices[i],left)<target) break
        for(let j=i;j>=0;--j) {
          const next=prices[i]+prices[j]
          if (next<=high || ceiling(next,left)<target) break
          if (next>target) continue
          prices.push(next)
          words.push([i,j])
          if (extend(left)) return true
          words.pop()
          prices.pop()
        }
      }
    }
    // An increment of any smaller register cannot exceed high.
    prices.push(high+1)
    words.push([prices.length-2])
    if (extend(remaining-1)) return true
    words.pop()
    prices.pop()
    return false
  }
  const found=extend(cost)
  console.log({target,cost,found,seen})
  return found ? words : null
}

// Reconstruct unshifted prices directly from the register references.
function check(words) {
  const scores=[]
  let calls=0
  for(const word of words) {
    assert.ok(word.length<=2)
    calls+=word.length
    let value=1
    for(const i of word) {
      assert.ok(Number.isInteger(i) && 0<=i && i<scores.length)
      value+=scores[i]
    }
    scores.push(value)
  }
  return {scores,calls,rows:scores.length}
}

assert.equal(search(100000,34),null)
const words=search(100000,35)
assert.ok(words)
assert.equal(check(words).calls,35)
assert.equal(check(words).scores.at(-1),99999)
const j=words.length-1
// Include both adjacent scores. Compute 10 times 100000 as 8x+2x.
words.push([j],[j,j],[j+2,j+2],[j+3,j+3],[j+4,j+2],[j+5])
const result=check(words)
assert.equal(result.rows,26)
assert.equal(result.calls,45)
for (const d of [99999,100000,999999,1000000]) assert.ok(result.scores.includes(d))
console.log(JSON.stringify({...result,words}))
