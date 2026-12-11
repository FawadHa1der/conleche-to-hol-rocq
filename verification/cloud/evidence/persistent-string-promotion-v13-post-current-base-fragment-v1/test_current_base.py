"""Pure fragment tests with fictional recipes and readers; no runtime imports."""
import ast
import builtins
import copy
import hashlib
import json
from pathlib import Path
import unittest

R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-v13-post-current-base-fragment-v1'
BASE=E/'persistent-string-promotion-gate-materialization-root-post-source-v8/current_base.py'
MIGRATION=E/'persistent-string-promotion-recovery-gate-source-v13/source_migration.py'
RECIPE=C/'persistent-string-promotion-launch-candidate-v8.json'
PINS={str(BASE):'768cba84ccec3d95317ccc03767e732dda4eea4df47338b71af16c9ec884e401',str(MIGRATION):'b62997ab33ec7ed605cad3a560cb333ec1b6e4e6e6c0c6688e4acdcbfd46f3ed',str(RECIPE):'5c01f09e1a6e11931e67ee7fe826d4034ab3117aa3b4d54bd9eb629306b85e0b'}
def read(path):
    raw=path.read_bytes();assert hashlib.sha256(raw).hexdigest()==PINS[str(path)];return raw
baseline=read(BASE).decode();migration=read(MIGRATION).decode();recipe_context=json.loads(read(RECIPE))
source=(H/'current_base.py').read_text();assert hashlib.sha256(source.encode()).hexdigest()=='e55c532da9da153825248d02c80478427d6ef4925880c66855af93b093652d96'
report=json.loads((H/'derivation.json').read_text())
node=next(n for n in ast.parse(migration).body if isinstance(n,ast.FunctionDef)and n.name=='v10_current_plan')
function_source=ast.get_source_segment(migration,node)

def need(value,message):
    if not value:raise ValueError(message)
def ref(path,sha):return {'path':str(path),'sha256':sha}
def same(left,right):return json.dumps(left,sort_keys=True,separators=(',',':'),allow_nan=False)==json.dumps(right,sort_keys=True,separators=(',',':'),allow_nan=False)
MIGRATION_REF=ref(MIGRATION,PINS[str(MIGRATION)])

def specimen():
    descriptor={'path':'/fictional/current-recipe.json','sha256':'a'*64}
    historical={'recipe':{'path':'/fictional/old-recipe.json','sha256':'b'*64},'concrete_recipe':{'old':True},'command_argv':['fictional-old-command'],'expected_request_sha256':'c'*64,'build':'/fictional/old-build','outer_log':'/fictional/old-log','outer_evidence':'/fictional/old-evidence','resource_contract':{'fictional_limit':17,'unchanged':True},'driver_sha256':'d'*64,'partial_certificate_sha256':'e'*64,'expected_reuse':577,'expected_fresh':117,'retained_origin_evidence':[{'fictional_only':True,'sha256':'f'*64}]}
    plan={'recipe':copy.deepcopy(descriptor),'current_recipe':copy.deepcopy(descriptor)}
    recipe={'schema':'persistent_string_promotion_v8_recovery_source_plan_v1','concrete_recipe':{'fictional_current':True},'command_argv':['fictional-current-command'],'expected_request':{'sha256':'1'*64},'destinations':{'build':'/fictional/current-build','log':'/fictional/current-log','outer_evidence':'/fictional/current-evidence'},'resource_contract':copy.deepcopy(historical['resource_contract']),'producer':{'sha256':historical['driver_sha256']},'baseline_partial_result':{'sha256':historical['partial_certificate_sha256']},'expected_reuse':577,'expected_fresh':117}
    return historical,plan,recipe

class Reader:
    def __init__(self,plan,recipe,raw=None):self.plan=plan;self.recipe=recipe;self.source=migration if raw is None else raw;self.calls=[]
    def raw(self,descriptor):
        assert descriptor==MIGRATION_REF
        self.calls.append(('raw',copy.deepcopy(descriptor)));return self.source
    def doc(self,descriptor):
        assert descriptor==self.plan['current_recipe']
        self.calls.append(('doc',copy.deepcopy(descriptor)));return self.recipe

def setup_fragment(compiles=None):
    def tracked_compile(tree,filename,mode,**kwargs):
        if compiles is not None:compiles.append((copy.deepcopy(tree),filename,mode,dict(kwargs)))
        return builtins.compile(tree,filename,mode,**kwargs)
    ns={'ast':ast,'E':E,'need':need,'ref':ref,'same':same,'compile':tracked_compile}
    exec(builtins.compile(ast.parse(source),'<pure-current-base-fragment>','exec'),ns)
    return ns['current_base']

class ConservationTests(unittest.TestCase):
    def test_exact_four_source_substitutions_and_inverse(self):
        result=baseline
        self.assertEqual(len(report['exact_substitutions']),4)
        for old,new in report['exact_substitutions'].items():
            self.assertEqual(result.count(old),1);result=result.replace(old,new)
        self.assertEqual(result,source)
        for old,new in reversed(list(report['exact_substitutions'].items())):result=result.replace(new,old)
        self.assertEqual(result,baseline)

    def test_fragment_only_one_definition_no_module_import(self):
        tree=ast.parse(source)
        self.assertEqual(len(tree.body),1)
        self.assertIsInstance(tree.body[0],ast.FunctionDef)
        self.assertEqual(tree.body[0].name,'current_base')
        self.assertFalse(any(isinstance(n,(ast.Import,ast.ImportFrom))for n in ast.walk(tree)))

    def test_selection_and_comparison_guards_byte_identical(self):
        first="selected=[node for node in tree.body"
        last="schema_nodes[0].value="
        self.assertEqual(source[source.index(first):source.index(last)],baseline[baseline.index(first):baseline.index(last)])
        self.assertIn("namespace={'require':need,'same_json':same}",source)
        self.assertIn("recipe=read.doc(plan['current_recipe'])",source)
        self.assertIn("return namespace['v10_current_plan'](historical,plan,recipe)",source)

    def test_selected_function_AST_only_one_schema_constant_changes(self):
        compiles=[];function=setup_fragment(compiles);historical,plan,recipe=specimen()
        function(Reader(plan,recipe),{'ref':lambda key:MIGRATION_REF},plan,historical)
        self.assertEqual(len(compiles),1)
        actual,filename,mode,kwargs=compiles[0]
        expected=copy.deepcopy(node)
        schemas=[n for n in ast.walk(expected)if isinstance(n,ast.Constant)and n.value=='persistent_string_promotion_v5_recovery_source_plan_v1']
        self.assertEqual(len(schemas),1);schemas[0].value='persistent_string_promotion_v8_recovery_source_plan_v1'
        self.assertEqual(ast.dump(actual,include_attributes=False),ast.dump(ast.Module(body=[expected],type_ignores=[]),include_attributes=False))
        self.assertEqual((filename,mode),('<pinned V13 V10 projection with exact V8 schema>','exec'))
        self.assertEqual(kwargs,{'dont_inherit':True,'optimize':0})

    def test_exact_current_recipe_context_and_original_definition_pin(self):
        self.assertEqual(recipe_context['schema'],'persistent_string_promotion_v8_recovery_source_plan_v1')
        self.assertEqual(recipe_context['expected_reuse'],577);self.assertEqual(recipe_context['expected_fresh'],117)
        self.assertEqual(hashlib.sha256(function_source.encode()).hexdigest(),report['selected_definition_original_bytes_sha256'])
        self.assertFalse(report['execution_authorization']);self.assertFalse(report['post_or_acceptance_executed'])

class ProjectionTests(unittest.TestCase):
    def run_fixture(self,edit=None,raw=None):
        historical,plan,recipe=specimen()
        if edit is not None:edit(historical,plan,recipe)
        reader=Reader(plan,recipe,raw)
        result=setup_fragment()(reader,{'ref':lambda key:MIGRATION_REF},plan,historical)
        return historical,plan,recipe,result,reader

    def test_fictional_success_exact_seven_current_fields(self):
        historical,plan,recipe,result,reader=self.run_fixture()
        expected=dict(historical);expected.update(recipe=plan['current_recipe'],concrete_recipe=recipe['concrete_recipe'],command_argv=recipe['command_argv'],expected_request_sha256=recipe['expected_request']['sha256'],build=recipe['destinations']['build'],outer_log=recipe['destinations']['log'],outer_evidence=recipe['destinations']['outer_evidence'])
        self.assertEqual(result,expected)
        self.assertEqual([role for role,_ in reader.calls],['raw','doc'])

    def test_historical_producer_origin_resources_and_evidence_preserved(self):
        historical,plan,recipe,result,_=self.run_fixture()
        for key in ('resource_contract','driver_sha256','partial_certificate_sha256','expected_reuse','expected_fresh','retained_origin_evidence'):self.assertEqual(result[key],historical[key])
        self.assertIs(result['retained_origin_evidence'],historical['retained_origin_evidence'])
        self.assertEqual(historical,specimen()[0])

    def test_recipe_descriptor_mismatch_refuses(self):
        with self.assertRaisesRegex(ValueError,'fixed V5 recipe'):
            self.run_fixture(lambda h,p,r:p['recipe'].__setitem__('sha256','2'*64))

    def test_old_v5_and_v7_recipe_schemas_refuse(self):
        for version in (5,7):
            with self.subTest(version=version),self.assertRaises(ValueError):
                self.run_fixture(lambda h,p,r,version=version:r.__setitem__('schema',f'persistent_string_promotion_v{version}_recovery_source_plan_v1'))

    def test_resource_equation_mutation_refuses(self):
        with self.assertRaisesRegex(ValueError,'producer/origin/resources'):
            self.run_fixture(lambda h,p,r:r['resource_contract'].__setitem__('fictional_limit',18))

    def test_producer_equation_mutation_refuses(self):
        with self.assertRaises(ValueError):self.run_fixture(lambda h,p,r:r['producer'].__setitem__('sha256','3'*64))

    def test_original_partial_certificate_mutation_refuses(self):
        with self.assertRaises(ValueError):self.run_fixture(lambda h,p,r:r['baseline_partial_result'].__setitem__('sha256','4'*64))

    def test_reuse_and_fresh_equations_stay_exact(self):
        for field,wrong in [('expected_reuse',576),('expected_fresh',118)]:
            for where in ('historical','recipe','both'):
                def edit(h,p,r,field=field,wrong=wrong,where=where):
                    if where in ('historical','both'):h[field]=wrong
                    if where in ('recipe','both'):r[field]=wrong
                with self.subTest(field=field,where=where),self.assertRaises(ValueError):self.run_fixture(edit)

class SelectionGuardTests(unittest.TestCase):
    # These mutated raw-source strings are intentionally fictional. They test
    # only structural refusal after a supplied reader; no SHA authenticity of
    # fictional mutations is asserted. The success path uses pinned migration.
    def reject_source(self,raw,message):
        historical,plan,recipe=specimen()
        with self.assertRaisesRegex(ValueError,message):
            setup_fragment()(Reader(plan,recipe,raw),{'ref':lambda key:MIGRATION_REF},plan,historical)

    def test_wrong_migration_path_or_sha_refuses_before_reader(self):
        for field,value in [('path','/fictional/migration.py'),('sha256','5'*64)]:
            historical,plan,recipe=specimen();reader=Reader(plan,recipe);descriptor={**MIGRATION_REF,field:value}
            with self.assertRaisesRegex(ValueError,'fixed V13 current-plan source'):
                setup_fragment()(reader,{'ref':lambda key:descriptor},plan,historical)
            self.assertEqual(reader.calls,[])

    def test_missing_or_duplicate_selected_function_refuses(self):
        self.reject_source(function_source.replace('def v10_current_plan(', 'def fictional_other('),'one exact frozen')
        self.reject_source(function_source+'\n'+function_source,'one exact frozen')

    def test_missing_or_duplicate_schema_literal_refuses(self):
        old='persistent_string_promotion_v5_recovery_source_plan_v1'
        self.reject_source(function_source.replace(old,'fictional_schema'),'exact one original V5')
        altered=function_source.replace('    answer=dict(historical)',"    fictional_unused='"+old+"'\n    answer=dict(historical)")
        self.reject_source(altered,'exact one original V5')

    def test_schema_comparison_receiver_operator_and_chain_refuse(self):
        for before,after in [("recipe['schema']==","recovery['schema']=="),("recipe['schema']==","recipe['schema']!="),("recipe['schema']=='persistent_string_promotion_v5_recovery_source_plan_v1'","recipe['schema']=='persistent_string_promotion_v5_recovery_source_plan_v1'==True")]:
            self.reject_source(function_source.replace(before,after),'exact recipe schema equality')

    def test_unselected_top_level_code_is_not_executed(self):
        historical,plan,recipe=specimen();reader=Reader(plan,recipe,"raise RuntimeError('fictional top-level must not execute')\n"+function_source)
        answer=setup_fragment()(reader,{'ref':lambda key:MIGRATION_REF},plan,historical)
        self.assertEqual(answer['recipe'],plan['current_recipe'])

if __name__=='__main__':unittest.main()
