IDENTITY=set('mode uid gid dev ino nlink size mtime_ns ctime_ns'.split());ANCESTOR={'mode','dev','ino','nlink'};ROW={'path','expected_sha256','identity','ancestors','observed_sha256','bytes_observed','completed','error'}
def canonical_descriptor(p,h):
 check('canonical declared metadata path',type(p)is str and p.startswith('/')and str(Path(p))==p and '\x00'not in p and '\\'not in p and all(v not in ('','.','..','.env')and not v.endswith('.env')for v in p[1:].split('/')),p)
 check('primitive declared SHA256',type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,p)
def inventory_row(p,row,h):
 canonical_descriptor(p,h);check('inventory exact row fields',type(row)is dict and set(row)=={'path','expected_sha256','identity','ancestors'},p);check('inventory same path/digest',row['path']==p and row['expected_sha256']==h,p)
 identity=row['identity'];check('inventory primitive identity',type(identity)is dict and set(identity)==IDENTITY and all(type(v)is int for v in identity.values()),p);check('inventory regular single-link bounded leaf',stat.S_ISREG(identity['mode'])and identity['nlink']==1 and 0<=identity['size']<=256*2**20,p)
 ancestors=row['ancestors'];check('complete retained ancestor names',type(ancestors)is dict and set(ancestors)=={str(x)for x in Path(p).parents},p)
 for name,entry in ancestors.items():check('primitive retained directory identity',type(entry)is dict and set(entry)==ANCESTOR and all(type(v)is int for v in entry.values())and stat.S_ISDIR(entry['mode'])and entry['nlink']>=1,name)
 return identity['size']
total=0
for p,row in inventory.items():total+=inventory_row(p,row,pins[p])
check('inventory exact total under2GiB',total==1879111469 and total<=2*2**30)
journals={}
for name in ['first-pass.jsonl','second-pass.jsonl']:
 raw=read(A/name);check('journal newline framing',raw.endswith(b'\n'));rows=raw.splitlines();check('journal exact15714 rows',len(rows)==15714,name);total=0
 for path,line in zip(sorted(pins),rows):
  row=strict(line);check('journal closed completed row',type(row)is dict and set(row)==ROW and row['completed']is True and row['error']is None,path);check('journal sorted exact path and hashes',row['path']==path and row['observed_sha256']==row['expected_sha256']==pins[path],path)
  check('journal typed byte size',type(row['bytes_observed'])is int and row['bytes_observed']==inventory[path]['identity']['size'],path);check('journal exact leaf and ancestor identity',same(row['identity'],inventory[path]['identity'])and same(row['ancestors'],inventory[path]['ancestors']),path);total+=row['bytes_observed']
 check('journal exact complete byte total',total==1879111469,name);journals[name]={'rows':len(rows),'bytes_observed':total,'retained_file_bytes':len(raw),'sha256':checked[str(A/name)]}
check('both journal retained bytes identical',read(A/'first-pass.jsonl')==read(A/'second-pass.jsonl'))
