"""Check all six row tags and the read-only footprint of the pin table."""
import itertools
import re
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError('Enable assertions')
here = Path(__file__).resolve().parent
root = here.parents[3]
sys.path.insert(0, str(here.parents[1]))
from rocq_dependencies import plan

native = Path('/workspace/.proof-native')
extra = [here.parent / 'name-promotion-control-f7-independent-source-v2/generated-source-snapshots',
         native / 'linux-generated', native / 'checker-byte-groups-v1', native / 'checker-link-segments-v3']
selection = plan(['AguaLPendingSourceStep','AguaLELFWorkerSelection'], extra_roots=extra)
modules = selection['modules']
assert len(modules) == 5529 and sum(len(x['imports']) for x in modules.values()) == 70278


def source(unit):
    return (root / modules[unit]['path']).read_text()


# This parser checks the known generated format only. The Rocq proof
# independently checks arrayProgramSafeb on the actual program.
calls = {}
direct = set()
for unit in sorted(m for m in modules if re.fullmatch(r'AguaCheckerSourcePart\d+', m)):
    code = source(unit)
    names = {key: name for name,key in re.findall(r'\("([^"]+)",(AguaCheckerSourceFn\d+)\)',code)}
    for fn,body in re.findall(r'Definition (AguaCheckerSourceFn\d+) .*?\n  (.+)\n',code):
        name = names[fn]
        assert name not in calls
        calls[name] = set(re.findall(r'AguaL\.Call \[[^\]]*\] "([^"]+)"',body))
        if re.search(r'AguaL\.(?:St64T?|St32T) 128%nat|AguaL\.Copy(?:64|8W) \(AguaL\.(?:Plain|Tier) 128%nat',body):
            direct.add(name)
assert len(calls) == 1819 and not set().union(*calls.values()).difference(calls)
writers = direct.copy()
while True:
    updated = writers | {n for n,reachable in calls.items() if reachable & writers}
    if updated == writers:
        break
    writers = updated
assert direct == {'intern_reserved_pins','rom_names_to'}
assert writers == set(re.findall(r'"([^"]+)"', source('AguaLPendingPinFrame')))
print('Checked',len(calls),'functions. Possible writers to array 128 including callers',sorted(writers))

def norm(s):
    return re.sub(r'\s+','',s)
def has(unit,s):
    assert norm(s) in norm(source(unit)),(unit,s)
src=source('AguaLPendingBranch')
imports=re.search(r'From ConLeche Require Import ([^.]+)\.',src,re.S).group(1).split()
for i in imports: assert source(i)
assert not re.search(r'\b(?:Axiom|Axioms|Admitted|admit|Parameter|Parameters|Abort|Conjecture|Hypothesis|Hypotheses)\b',src)
assert src.count('Proof.')==src.count('Qed.')==6
assert src.count('(')==src.count(')') and src.count('[')==src.count(']')
assert re.findall(r'AguaLPendingBranch\.(\w+)',src.split('Print Assumptions')[1])==['decoded_eligible','ordinary_flag','inductive_flag','eligible_flag']
has('AguaLPendingBranch', '''Theorem eligible_flag graph levels base raw i d k entry start ci vk defer :
  AguaLPreparedSourceRows.Row levels base raw i d ->
  NameStores graph base -> nameScratchOpen graph = false ->
  NamesPinned base (W 1) checkerReservedPrimaryNames ->
  words (heap entry) (tier0 128) = words base (tier0 128) ->
  locals entry 2%nat = declWord base (W (Z.of_nat i)) 1 ->
  locals entry 3%nat = installName base (W (Z.of_nat i)) ->
  AguaLInstallBranchTrace.Branch AguaCheckerSourceProgram k "pin_in" entry start ci vk defer ->
  defer = AguaLPendingSourceOrder.eligible d.''')
has('AguaLErecCiWrites','declWord m index offset := readWord m(tier0 67)(add(W offset)(mul(W 8)index)).')
has('AguaLInstallRowName','installTagIndex index:=add(W 1)(mul(W 8)index).')
has('AguaLFrontInductiveRowMeaning','declarationRow m row=[W 6;W 0;base;count;parameterWord;W 0;W 0;W 0]')
has('AguaLFrontUtf8Declarations','decodeConstant before=Some after->cv_name after=cv_name before')
for which,start,stop in [('nat',15,30),('reduce',44,46)]:
    has('AguaCheckerPinInMeaning','Theorem checker_pin_in_'+which+' before graph fuel s key name values final')
    has('AguaCheckerPinInMeaning',f'"pin_in"[key;W {start};W {stop}]s=Ok(values,final)')
    has('AguaLInstallBranchTrace',f'pinName[locals s 3%nat;W {start};W {stop}]s=Ok(pinValues,called)')
for expression in ('Name_mem (cv_name cv) CoreNative.CoreNative.natOpNames || Name_mem (cv_name cv) CoreNative.CoreNative.natDivModNames',
                   'Name_mem (cv_name cv) SourceTrustStage.SourceTrustStage.reduceOpNames'):
    has('AguaLPendingSourceOrder',f'if {expression} then false else true')
    has('AguaLPendingBranch',f'if {expression.replace("(cv_name cv)","name")} then false else true')
tags={int(t):ctor for t,ctor in re.findall(r'DeclarationForm cv value height\[W (\d);.*?\]\((Decl\w+)',source('AguaLFrontDeclRichAssembly'))}
assert tags=={1:'DeclAxiom',2:'DeclDefn',3:'DeclThm',4:'DeclOpaque',5:'DeclQuot'}
tags[6]='DeclInd'
for (tag,ctor),nat,divmod,reduce in itertools.product(tags.items(),(False,True),(False,True),(False,True)):
    source_flag={'DeclDefn':not (nat or divmod),'DeclThm':True,'DeclOpaque':not reduce}.get(ctor,False)
    branch_flag={2:int(nat or divmod)==0,3:True,4:int(reduce)==0}.get(tag,False)
    assert source_flag==branch_flag
print('Static only. Public theorem, imported sources, pin intervals, tag addresses, metadata and 48 branch cases agree.')
print("Static selection only. No proof acceptance. full_port_complete=false")
