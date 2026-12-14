"""Extract only the tested pure driver stage for independent early review."""
import ast,hashlib
from pathlib import Path
O=Path(__file__).parent.resolve();raw=(O/'build.draft03.py').read_bytes()
assert hashlib.sha256(raw).hexdigest()=='087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903'
text=raw.decode();wanted={'need','same','descriptor','pairs','floating','strict','encode','ref','Metadata','params','constant','assigned','replace_assignments','selected_pin','future_paths','external_path','clearance','_static','build_static','_driver','build_driver'}
parts=['"""Pure standalone driver-source stage. Held buffers only; no issuance or I/O."""'];found=set()
for node in ast.parse(text).body:
 if isinstance(node,(ast.Import,ast.ImportFrom,ast.Assign)):parts.append(ast.get_source_segment(text,node))
 elif isinstance(node,(ast.FunctionDef,ast.ClassDef))and node.name in wanted:parts.append(ast.get_source_segment(text,node));found.add(node.name)
assert found==wanted
out=('\n\n'.join(parts)+'\n').encode();ast.parse(out)
with(O/'driver.draft01.py').open('xb')as f:f.write(out)
print({'source_sha256':hashlib.sha256(out).hexdigest(),'bytes':len(out),'exact_named_functions':sorted(found),'actual_target_writes':False})
