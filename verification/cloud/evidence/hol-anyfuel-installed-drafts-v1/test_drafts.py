"""Offline tests for unaccepted theorem drafts. No prover or build invocation."""
from shapes import *
import unittest
A,GEN,BR,FINAL=UNITS
sources={u:getunit(u) for u in UNITS}
class Drafts(unittest.TestCase):
    def test_all_six(self):
        r=analyze(sources)
        self.assertEqual((len(r['exports']),r['binders'],r['explicit_calls'],r['arguments']),(6,210,15,194))
        self.assertEqual(len(type0['constants']),2859)
        self.assertEqual(len(additional()),7)
        self.assertEqual(sha((HERE/'draft-source-map.json').read_bytes()),'6add009c5c814963534df8841ab03807cc29b68af4c3a628771c68de097a3373')
    def test_pin_and_closure(self):
        p=plan()
        self.assertEqual(p,json.loads((HERE/'draft-source-map.json').read_bytes()))
        self.assertEqual([s['additional_units'] for s in p['stages']],[1,1,1,87,1,880,157,54,20,1])
        self.assertEqual(p['combined_map_units'],2422)
        self.assertEqual(p['additional_dependencies_of_final'],1203)
        self.assertFalse(p['excess_staged_vs_exact'] or p['excess_outside_parent_and_tail'])
        self.assertFalse(p['proof_acceptance'] or p['full_port_complete'])
        self.assertEqual(sha(getunit(LIT)),'29a45d5f1d63fa8976a692a6e2b75fbf1efee96953dde639da6a3b81dca73bdc')
        self.assertEqual(sha(statement(OLD,OLD.upper())),'3db367e86684ebc8521a31d43513f6890455300291e17a61dcac3bc7a229c1c3')
    def test_legacy_projection(self):
        ev=C/'evidence/hol-rows-716-1001-v3'
        review=json.loads((ev/'component-review.json').read_bytes())
        self.assertEqual(review['runtime_log_sha256'],'5c09ef152e49cafb5cd782cea1eee02f6b30289be813dba6f96d86c31d91d209')
        self.assertEqual(sha((ev/'checked-replay.json').read_bytes()),review['review_sha256'])
    def test_invented_name(self):
        with self.assertRaisesRegex(ValueError,'unbound names'):quote('!x:num. x=unbound')
    def test_equal_typed_capture(self):
        with self.assertRaisesRegex(ValueError,'type clash'):quote('!x:num. x=T')
    def test_extra_dependency_cycle(self):
        with self.assertRaisesRegex(ValueError,'cycle'):order(['X'],set(),{'X':{'dependencies':['Y']},'Y':{'dependencies':['X']}})
def mutation(unit,needle,swap):
    def run(self):
        text=sources[unit]
        self.assertIn(needle,text)
        changed=text.replace(needle,swap,1)
        self.assertNotEqual(changed,text)
        with self.assertRaises(ValueError):analyze({**sources,unit:changed})
    return run
for desc,unit,needle,swap in [
 ('trust',A,'= prove','= new_axiom'),
 ('array',BR,'"SOURCE_ANYFUEL_ROW_PREFIX_GOOD",','"SOURCE_ANYFUEL_OTHER",'),
 ('closure',FINAL,'hyp th<>[]','hyp th=[]'),
 ('owner',GEN,'open Source_generated_step;;',''),
 ('fresh_fuel',FINAL,'source_pureKnot mode anyFuel','source_pureKnot mode 0'),
 ('extra_gate',FINAL,'SetTheory S /\\','SetTheory S /\\ T /\\'),
 ('same_witness',FINAL,'?ctx hs outs st g stream gens.','?ctx hs outs st g gens stream.'),
 ('premise_order',FINAL,'source_nthOption generated j=SOME row','source_nthOption generated tag=SOME row'),
 ('same_tag',FINAL,'source_callRecursor rd c','j'),
 ('point_swap',FINAL,'tag i v in','tag v i in'),
 ('exact_env',FINAL,'(source_tgtStoredRules(Env_find genEnv)','(source_tgtStoredRules(Env_find finalEnv)'),
 ('same_reading',FINAL,'interp S finalval finalEnv','interp S next finalEnv'),
 ('prefix_frame',FINAL,r'psi(\i. st_empty S)(source_readFields',r'psi rho(source_readFields'),
 ('empty_frame',GEN,'source_generatedCall S cval env phi point rho','source_generatedCall S cval env phi point (\\i. st_empty S)'),
 ('prior_value',FINAL,'source_generatedIHValues S next genEnv','source_generatedIHValues S finalval genEnv'),
 ('pred_step',GEN,'graph(pred(tag,(k,fields)))','graph domain'),
 ('tag_minor',GEN,'source_generatedMinorValue S g rd prefix tag k','source_generatedMinorValue S g rd prefix k tag'),
 ('ih_fields',GEN,'prefix fields\n        (graph','prefix prefix\n        (graph'),
 ('no_decode',GEN,'(?k fields. decode z(tag,(k,fields)))','T'),
 ('same_class',BR,'source_getDefault(source_readClasses rd)j 0','source_getDefault(source_readClasses rd)0 0'),
 ('same_type',BR,'source_genMajor g c(LENGTH(source_genPrefix g))','source_genMajor g j(LENGTH(source_genPrefix g))'),
 ('same_bound',GEN,'member g rd prefix z)','member g rd prefix v)'),
 ('lookup_index',A,'source_majorIdxAt(source_passShape q)j','source_majorIdxAt(source_passShape q)0'),
 ('subst',A,'Level_substFn phi(cv_lparams(FST row))us','phi'),
 ('grade',BR,'source_goodFields S cval env phi','source_goodFields S cval env (\\n. 0)'),
 ('explicit_type',FINAL,'§nested:bool§','§nested:num§'),
 ('specialize_order',FINAL,'§i:V§;\n    §v:V§','§v:V§;\n    §i:V§'),
 ('specialize_env',FINAL,'§source_classFeR(source_passShape q)','§source_classFeR p')]:
    setattr(Drafts,'test_mutation_'+desc,mutation(unit,needle.replace('§',chr(96)),swap.replace('§',chr(96))))
if __name__=='__main__':unittest.main()
