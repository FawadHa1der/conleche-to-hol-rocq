"""Finite pinned-source AST/context audit; not a Rocq parser or proof checker."""
import hashlib
import importlib.util
from pathlib import Path

ROOT=Path('/workspace/conleche-to-hol-rocq')
CLOUD=ROOT/'verification/cloud'
GENERATED=Path('/workspace/.proof-native/linux-generated')
PARSER=CLOUD/'evidence/audit-name-promotion-reader-f5-literals-v1.py'


def sha(path):return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def audit():
    assert sha(PARSER)=='8b20657e5e04071fcfdbb4f5ba53c3a39dc62206c5b9083d914ac7dc7c792ae3'
    spec=importlib.util.spec_from_file_location('f7_pinned_literal_parser',PARSER)
    parser=importlib.util.module_from_spec(spec);spec.loader.exec_module(parser)
    control=ROOT/'rocq/AguaLArenaNamePromotionControl.v'
    handles=ROOT/'rocq/AguaLArenaLevelColumnCode.v'
    readers=ROOT/'rocq/AguaLArenaNamePromotionReaderExpr.v'
    put=ROOT/'rocq/AguaLArenaNamePromotionPutTrace.v'
    defs={}
    for path,groups in [(handles,{'handleTagExpr':['u'],'handleTierExpr':['u'],'handleIndexExpr':['u']}),
                        (readers,{n:[]for n in ['pnArmTagRead','pnArmTierRead','pnArmIndexRead','pnArmWidthGuard',
                         'pnArmClosedGuard','pnArmStringParent','pnArmStringOffset','pnArmStringLength',
                         'pnArmNumberParent','pnArmNumberValue']}),
                        (control,{'pnAbortGuard':['c'],'pnCountGuard':['base'],**{n:[]for n in
                         ['pnAnonBody','pnStringBody','pnNumberBody','pnArmBody','exactPnArm',
                          'pnMemoValueExpr','pnOuterTail','pnOuterBody','exactPromoteN']}})]:
        for name,params in groups.items():defs[name]=(params,parser.parse(parser.definition(path,name)[0]))
    def expand(node):
        if isinstance(node,str):
            if node in defs:
                params,body=defs[node];assert not params;return expand(body)
            return node
        head,*args=node
        if isinstance(head,str)and head in defs:
            params,body=defs[head];assert len(params)==len(args)
            return expand(parser.subst(body,dict(zip(params,args))))
        return [expand(x)for x in node]
    comparisons=[];contexts={};traces={}
    def nodes(node,path=()):
        yield path,node
        if isinstance(node,list):
            for i,child in enumerate(node):yield from nodes(child,path+(i,))
    def paths(stmt):
        if stmt=='Skip':return [([],False)]
        assert isinstance(stmt,list),stmt
        op=stmt[0]
        if op=='Seq':
            result=[]
            for first,terminated in paths(stmt[1]):
                if terminated:result.append((first,True))
                else:
                    for second,done in paths(stmt[2]):result.append((first+second,done))
            return result
        if op=='Ite':
            return [([{'condition':stmt[1],'answer':choice}]+events,done)
                    for choice,branch in [(True,stmt[2]),(False,stmt[3])]
                    for events,done in paths(branch)]
        if op in ('Assign','Call','Return','Stop'):
            return [([{'statement':stmt}],op in ('Return','Stop'))]
        raise AssertionError(('unexpected literal statement',stmt))
    for alias,original,part in [('exactPnArm','AguaCheckerSourceFn1307','AguaCheckerSourcePart040.v'),
                                ('exactPromoteN','AguaCheckerSourceFn1347','AguaCheckerSourcePart042.v')]:
        original_path=GENERATED/part
        text,line=parser.definition(original_path,original)
        literal=parser.parse(text);expanded=expand(alias)
        assert expanded==literal,(alias,'full AST mismatch')
        body=literal[3]
        context=[{'path':list(path),'ast':node}for path,node in nodes(body)
                 if isinstance(node,list)and node[0]in ('Call','Assign','Return','Ite','Stop')]
        successful=[events for events,terminated in paths(body)
                    if terminated and events[-1].get('statement',[None])[0]=='Return']
        assert len(successful)==3,(alias,len(successful))
        comparisons.append({'alias':alias,'source':str(control),'source_sha256':sha(control),
                            'original_path':str(original_path),'original_sha256':sha(original_path),
                            'original_declaration':original,'original_line':line,
                            'full_declaration_ast_equal':True,'nparams':literal[1],'nlocals':literal[2],
                            'literal_declaration_text':text,'literal_declaration_sha256':hashlib.sha256(text.encode()).hexdigest()})
        contexts[original]=context;traces[original]=successful
    calls=lambda events:[e['statement'][2]for e in events if e.get('statement',[None])[0]=='Call']
    assert [calls(t)for t in traces['AguaCheckerSourceFn1347']]==[
        [],['"pn_find"'],['"pn_find"','"pn_arm"','"pn_find"','"pn_put"']]
    assert [calls(t)for t in traces['AguaCheckerSourceFn1307']]==[
        ['"pi_nanon"'],['"promote_n"','"pi_nstr"'],['"promote_n"','"pi_nnum"']]
    outer_miss=traces['AguaCheckerSourceFn1347'][2]
    outer_calls=[e['statement']for e in outer_miss if e.get('statement',[None])[0]=='Call']
    assert outer_calls[1]==['Call',['__list__','5'],'"pn_arm"',
                          ['__list__',['Binary','BSub',['Var','0'],['Const',['W','1']]],['Var','1']]]
    assert outer_calls[2]==['Call',['__list__','2','3','4'],'"pn_find"',['__list__',['Var','1'],['Const',['W','0']]]]
    assert outer_calls[3]==['Call',['__list__','6'],'"pn_put"',
                          ['__list__',['Var','1'],['Const',['W','0']],['Var','5'],['Var','2'],['Var','3']]]
    assert outer_miss[-1]['statement']==['Return',['__list__',['Var','5']]]
    for branch,loads,interner in [(1,['5','6','7'],'"pi_nstr"'),(2,['5','6'],'"pi_nnum"')]:
        statements=[e['statement']for e in traces['AguaCheckerSourceFn1307'][branch]if 'statement'in e]
        child=next(i for i,s in enumerate(statements)if s[0]=='Call'and s[2]=='"promote_n"')
        assert [s[1]for s in statements[3:child]]==loads
        assert statements[child]==['Call',['__list__','5'],'"promote_n"',['__list__',['Var','0'],['Var','5']]]
        assert statements[child+1][2]==interner
    put_text,put_line=parser.definition(GENERATED/'AguaCheckerSourcePart040.v','AguaCheckerSourceFn1311')
    put_tree=parser.parse(put_text);tail=parser.parse(parser.definition(put,'pnPutValueTail')[0])
    assert put_tree[1:3]==['5','13']
    assert put_tree[3][0]=='Seq' and put_tree[3][1][0]=='Ite'
    assert put_tree[3][1][1]==['Compare','Eq',['Var','3'],['Const',['W','0']]]
    assert put_tree[3][1][3]=='Skip' and put_tree[3][2]==tail
    upstream=Path('/workspace/upstream-con-agua/ConAgua/Arena/Promote.lean')
    text=upstream.read_text()
    arm=text[text.index('def pnArm :'):text.index('/-- `promote_n(f, h)`')]
    outer=text[text.index('def promoteNL :'):text.index('/-! ## Levels and level lists')]
    assert arm.count('q := call promote_n(f, q);')==2 and 'f - 1' not in arm
    assert 'r := call pi_nanon();'in arm
    assert outer.count('(fd, j, d) := call pn_find(h, 0);')==2
    assert outer.index('if f == 0')<outer.index('if ⟦h⟧.tier == 0')<outer.index('call pn_find')
    assert 'r := call pn_arm(f - 1, h);'in outer and 'u := call pn_put(h, 0, r, fd, j);'in outer
    return {'schema':'name_promotion_control_f7_full_literal_context_audit_v1',
            'full_declarations':comparisons,'all_call_assignment_guard_return_contexts':contexts,
            'successful_symbolic_source_paths':traces,
            'source_successful_paths':'Three syntactic successful branches per declaration, each with exact AST conditions; no assertion that symbolic paths are feasible or total.',
            'put_entry_context':{'original_declaration':'AguaCheckerSourceFn1311','line':put_line,
                'source':str(put),'source_sha256':sha(put),
                'existing_put_template':{'path':str(ROOT/'rocq/AguaLArenaMemoPutCode.v'),
                                        'sha256':sha(ROOT/'rocq/AguaLArenaMemoPutCode.v')},
                'existing_literal_bridge':{'path':str(ROOT/'rocq/AguaLArenaNamePromotionMemoCalls.v'),
                                          'sha256':sha(ROOT/'rocq/AguaLArenaNamePromotionMemoCalls.v')},
                'complete_literal_sha256':hashlib.sha256(put_text.encode()).hexdigest(),
                'fresh_test':put_tree[3][1][1],'hit_body':'Skip','value_tail':tail,
                'full_fresh_body_identity':'Existing pinned pn_put_literal connects exactMemoPut/memoGrowBlock to Fn1311; no newly assumed fresh/growth endpoint.'},
            'upstream':{'path':str(upstream),'sha256':sha(upstream),'pn_arm':arm,'promote_n':outer},
            'pinned_parser':{'path':str(PARSER),'sha256':sha(PARSER)},
            'second_probe_uses_successor_state_and_supplies_both_put_arguments':True,
            'arm_child_source_fuel_unchanged':True,'outer_decrements_source_fuel_once':True,
            'anonymous_child_calls':0,'proof_tools_executed':False,
            'formal_correspondence_or_proof_acceptance':False,'full_port_complete':False}


if __name__=='__main__':
    import json
    result=audit()
    print(json.dumps(result,indent=2,sort_keys=True))
