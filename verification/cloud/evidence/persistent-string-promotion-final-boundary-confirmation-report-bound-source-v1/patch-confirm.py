"""Source-only exact physical-capture report bound correction; no confirmer execution."""
import argparse,ast,copy,hashlib,json,stat
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=E/'persistent-string-promotion-final-boundary-confirmation-report-bound-source-v1';H8=E/'persistent-string-promotion-final-boundary-review-root-launch-source-v8'
EXPECTED_INPUT_SHA='6ac92b4635cf9ec3db12d147358f4cd154e8990e8b2db62c48bcf947954cda3f'
ROOT_SHA='19c052d555a6617d8b565967bdf58e545af48aaf94923d546122c4c433da2274'
PHYSICAL_PATH=E/'persistent-string-promotion-final-boundary-review-v8/physical-capture.json'
RHS="(128*2**20 if p == A/'physical-capture.json' else 64*2**20)"
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def sha(b):return hashlib.sha256(b).hexdigest()
def encode(v):return(json.dumps(v,indent=2,sort_keys=True)+'\n').encode()
def ref(p,h):return {'path':str(p),'sha256':h}
def read(p,h):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and p.resolve()==p and stat.S_ISREG(s.st_mode)and s.st_nlink==1 and s.st_size<=16*2**20
 b=p.read_bytes();z=p.lstat();assert(s.st_ino,s.st_size,s.st_mtime_ns,s.st_ctime_ns)==(z.st_ino,z.st_size,z.st_mtime_ns,z.st_ctime_ns)and sha(b)==h;return b
def patch(raw):
 assert sha(raw)==EXPECTED_INPUT_SHA
 before=ast.parse(raw);fn=[n for n in before.body if isinstance(n,ast.FunctionDef)and n.name=='raw'];assert len(fn)==1
 comparisons=[n for n in ast.walk(fn[0])if isinstance(n,ast.Compare)and ast.dump(n,include_attributes=False)==ast.dump(ast.parse('p.stat().st_size<=64*2**20',mode='eval').body,include_attributes=False)];assert len(comparisons)==1
 rhs=comparisons[0].comparators[0];offsets=[0]
 for line in raw.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
 start=offsets[rhs.lineno-1]+rhs.col_offset;end=offsets[rhs.end_lineno-1]+rhs.end_col_offset
 new=raw[:start]+RHS.encode()+raw[end:];after=ast.parse(new)
 expected=copy.deepcopy(before);target=[n for n in ast.walk(expected)if isinstance(n,ast.Compare)and ast.dump(n,include_attributes=False)==ast.dump(comparisons[0],include_attributes=False)];assert len(target)==1;target[0].comparators[0]=ast.parse(RHS,mode='eval').body
 assert ast.dump(expected,include_attributes=False)==ast.dump(after,include_attributes=False)
 defs=lambda t,b:{n.name:(ast.dump(n,include_attributes=False),ast.get_source_segment(b.decode(),n))for n in t.body if isinstance(n,ast.FunctionDef)}
 a,b=defs(before,raw),defs(after,new);assert set(a)==set(b)=={'raw','doc','ref','same','save'}and all(a[k]==b[k]for k in a if k!='raw')
 assert new[:start]==raw[:start]and new[start+len(RHS):]==raw[end:]
 compile(new,'<corrected inert confirmer>','exec',dont_inherit=True,optimize=0)
 report={'schema':'persistent_string_promotion_boundary_confirmation_report_bound_source_conservation_v1','input_sha256':sha(raw),'output_sha256':sha(new),'sole_function_changed':'raw','unchanged_functions':['doc','ref','same','save'],'all_bytes_outside_comparator_rhs_identical':True,'all_other_AST_identical':True,'old_rhs':'64*2**20','new_rhs':RHS,'exception_exact_path':str(PHYSICAL_PATH),'exception_bytes':128*2**20,'all_other_metadata_bytes':64*2**20,'payload_leaf_bytes_unchanged':256*2**20,'payload_aggregate_bytes_unchanged':2*2**30,'count_limit_unchanged':16384,'existing_stat_read_digest_checked_behavior_preserved':True,'new_generic_symlink_validator_added':False,'target_function_or_module_executed':False,**FALSE}
 return new,report
def main():
 parser=argparse.ArgumentParser();parser.add_argument('--parameters-path',required=True);parser.add_argument('--parameters-sha256',required=True);args=parser.parse_args();p=Path(args.parameters_path);assert p.parent==D
 parameters=json.loads(read(p,args.parameters_sha256));assert set(parameters)=={'schema','candidate','driver_root_review',*FALSE}and parameters['schema']=='persistent_string_promotion_boundary_confirmation_report_bound_parameters_v1'and all(parameters[k]is False for k in FALSE)
 assert parameters['candidate']==ref(H8/'confirm-boundary.candidate.py',EXPECTED_INPUT_SHA)
 assert parameters['driver_root_review']==ref(C/'persistent-string-promotion-final-boundary-review-root-source-review-v6.json',ROOT_SHA)
 root=json.loads(read(parameters['driver_root_review']['path'],ROOT_SHA));assert root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[]and root['proof_acceptance']is root['full_port_complete']is False
 raw=read(parameters['candidate']['path'],EXPECTED_INPUT_SHA);new,report=patch(raw)
 report.update(input_candidate=parameters['candidate'],corrected_candidate=ref(D/'confirm-boundary.candidate.py',sha(new)),driver_root_review=parameters['driver_root_review'],parameters=ref(p,args.parameters_sha256),generator=ref(Path(__file__),sha(Path(__file__).read_bytes())))
 files={'confirm-boundary.candidate.py':new,'source-conservation.json':encode(report)}
 for name in files:assert not(D/name).exists()and not(D/name).is_symlink()
 for name,b in files.items():
  with(D/name).open('xb')as f:f.write(b)
 print(json.dumps({'candidate':report['corrected_candidate'],'conservation':ref(D/'source-conservation.json',sha(files['source-conservation.json'])),'target_runtime_executed':False},sort_keys=True))
if __name__=='__main__':main()
