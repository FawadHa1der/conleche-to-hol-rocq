"""Read-only generated function census for the check_block workspace."""
from inspect_blocks import fn, ids, re
assert len(ids)==1819
def visit(root):
 reached=set()
 def follow(n):
  if n in reached:return
  reached.add(n)
  for callee in re.findall(r'Call \[[0-9;]*\] "([^"]+)"',fn(n)):follow(callee)
 follow(root)
 return reached
points=['check_block','check_block_inds','check_block_idx_sorts','check_block_ctors','cons_block_ctors','gen_rec_check_prep','target_rec_pins','class_rec_tys_ok','class_fe_r','flush_caches','block_shape_all_ctors','block_shape_with_sort']
subsets=[visit(name) for name in points]
workspace=lambda n:bool(re.search(r'(?:St64|St64T|St32T) 200\b|Copy(?:64|8W) \((?:Plain|Tier) 200\b',fn(n)))
control=lambda n:bool(re.search(r'(?:St64|St64T|St32T) 1\b|Copy(?:64|8W) \((?:Plain|Tier) 1\b',fn(n)))
def group(ns,predicate):return sorted(filter(predicate,ns))
for name,ns in zip(points,subsets):
 print(name,len(ns),'reachable,',len(group(ns,workspace)),'IW writers,',len(group(ns,control)),'CTL writers')
print('Direct IW writers:')
for n in group(subsets[0],workspace):print('%04d'%ids[n],n)
controls=group(subsets[0],control)
pattern=r'\(St64 1 \(Const \(W (\d+)\)\)'
other=[n for n in controls if len(re.findall(pattern,fn(n)))!=len(re.findall(r'\(St64 1\b',fn(n))) or re.search(r'(?:St64T|St32T) 1\b|Copy(?:64|8W) \((?:Plain|Tier) 1\b',fn(n))]
print('Direct CTL[200] writes:',[n for n in controls if '200' in re.findall(pattern,fn(n))])
print('Computed or other CTL writes:',other)
