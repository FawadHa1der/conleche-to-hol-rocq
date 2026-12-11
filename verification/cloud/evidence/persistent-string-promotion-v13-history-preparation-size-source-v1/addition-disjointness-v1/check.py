"""Source-map disjointness only; not filesystem absence or a complete later closure."""
import hashlib,json
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';D=Path(__file__).parent;checked={};checks=[]
def need(v,label):
 assert v,label
 checks.append(label)
def doc(path,h):
 p=Path(path);need(p.is_relative_to(C),'finite source metadata path '+p.name)
 raw=p.read_bytes();need(len(raw)<=32*2**20 and hashlib.sha256(raw).hexdigest()==h,'exact bounded metadata '+p.name)
 checked[str(p)]=h;return json.loads(raw)
B=E/'persistent-string-promotion-boundary-selection-v10-draft'
generation=doc(B/'binding-generation-v1/source-generation.json','ca9da00718622cf2e3540e99060fc43cca1f9c3cd0b948640515e8b5bdebd67a')
obsref=generation['root_source_observation'];obs=doc(obsref['path'],obsref['sha256'])
decref=obs['declaration'];decl=doc(decref['path'],decref['sha256']);cfgref=obs['configuration'];config=doc(cfgref['path'],cfgref['sha256'])
roleref=config['pending_pre_selection_descriptors']['role_specific_pre_selection_static_contract'];role=doc(roleref['path'],roleref['sha256'])
projection=doc(D.parent/'history-projection.json','0f5c4e0c89ce6a7bcbc2396ee2893ac7a90d8a75d7ffe88abe1e7b94573b9611')
summary=doc(D.parent/'summary-shape-review-v1/review.json','8b53dbb123f08ad22453cec4673234ddeae3b12a89d1c9be20329e25963f8664')
pins=decl['input_refs'];need(len(pins)==15714==decl['file_count'],'exact original selected SC domain')
binding=generation['outputs']['binding']['path'];history=projection['history_encoding_prediction']['future_path'];preparation=str(PurePosixPath(history).parent/'preparation-result.json')
need(binding==role['paths']['capture']['BINDING'],'new binding path matches selected root role contract')
need(str(PurePosixPath(history).parent)==role['paths']['capture']['DEST'],'projected H/preparation parent matches root destination')
names=['input-inventory.json','first-pass.jsonl','second-pass.jsonl','declared-input-refs.json','checked-input-refs.json']
five={name:str(PurePosixPath(role['paths']['capture']['ATTEMPT'])/name)for name in names}
categories={'binding':binding,'history':history,'preparation':preparation,**five}
need(len(categories)==8 and len(set(categories.values()))==8,'eight category paths pairwise distinct')
for name,path in categories.items():need(path not in pins,'category path absent from original SC '+name)
need(all(v is False for v in [generation['complete_final_phase_budget_admitted'],projection['final_phase_budget_admitted'],summary['final_phase_budget_admitted']]),'all source records retain false final admission')
report={'schema':'promotion_v13_source_addition_path_disjointness_v1','reviewer':'/root/phase_admission/raw_lifetimes','source_map_disjointness_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),'initial_selection':decref,'selected_role_contract':roleref,'category_paths':categories,'category_paths_pairwise_distinct':True,'every_category_path_absent_from_initial_selected_map':True,'conditional_addition_equation':'P_SC + bytes(binding) + bytes(H) + bytes(preparation) + sum(bytes(each of five capture metadata files)) counts each of these distinct declared paths once.','scope':'Set membership in authenticated source declarations only. The held binding already exists as source metadata; no filesystem absence is claimed for it or any other category. Other later U/K/R paths and control records remain excluded from this calculation.','future_metadata_width_assumption':'The separately reported five-file size uses an observed-width projection; this disjointness check does not turn those future fields or sizes into observations or fixed future bounds.','current_filesystem_absence_observed':False,'selected_payload_opened_or_statted':False,'actual_preparation_or_provider_called':False,'all_later_U_K_R_counted':False,'final_phase_budget_admitted':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(D/'review.json').open('x')as f:json.dump(report,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks':len(checks),'checked_files':len(checked),'distinct_addition_paths':8,'review_sha256':hashlib.sha256((D/'review.json').read_bytes()).hexdigest(),'current_filesystem_absence_observed':False,'final_phase_budget_admitted':False,'full_port_complete':False},sort_keys=True))
