#!/usr/bin/env python3
"""Preserve all name string slice bounds through original numeric-name and level applications."""
import argparse,hashlib
from pathlib import Path
from grow_clear_checker import ROOT,SOURCE_SHA
from front_name_level_frames_checker import CONFIG
from front_nonexpr_apply_frames_checker import INTERN
from embed_checker import read_program
TEXT=r'''From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import AguaL AguaLFirstCallAccepted AguaLCallOnlyFrame AguaLArenaNamePoolBounded AguaLFrontNamePoolReadFrame AguaLArenaSchemas
 AguaLExtraProtectedWrites AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame AguaLFrontIdFrame
 AguaCheckerSourceProgram AguaCheckerSourcePart001 AguaCheckerFrontIdEffects AguaCheckerFrontNNumApplyNonExpr AguaCheckerFrontLevelApplyNonExpr
 AguaCheckerFrontSuccNonExprFrame AguaCheckerFrontMaxNonExprFrame AguaCheckerFrontIMaxNonExprFrame AguaCheckerFrontParamNonExprFrame AguaCheckerFrontNNumNonExprFrame.
Import ListNotations AguaL AguaLFirstCallAccepted AguaLCallOnlyFrame AguaLArenaNamePoolBounded AguaLFrontNamePoolReadFrame AguaLArenaSchemas
 AguaLExtraProtectedWrites AguaLArenaExtraProtectedMemory AguaLArenaExtraConstructorFrame AguaLFrontIdFrame.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Local Opaque AguaCheckerSourceProgram exec invoke.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args();source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 text=TEXT
 for cap,stem,ctor,ra,sa,col,ca in CONFIG:
  if stem=='nstr':continue
  text+=f'''Theorem checker_{stem}_name_pool_bound fuel args s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"intern_{stem}"args s=Ok(values,final)->NamePoolBounded(heap s)->NamePoolBounded(heap final).
Proof.
 intro Run;pose proof(@call_extra_store_frame {ra} {sa} {col}(X64Words.X64Words.W {ca}){stem}ExpressionFrameCalls AguaCheckerSourceProgram fuel "intern_{stem}"args s values final
 ltac:(discriminate)ltac:(discriminate)ltac:(discriminate)checker_{stem}_expression_store_program eq_refl Run)as[Arrays Controls Bytes Globals Sizes].
 apply(extra_name_pool_bound {ctor} {col}(heap s)(heap final));try discriminate.
 constructor;[intros a E R S C;apply Arrays;assumption|exact Controls|apply Sizes].
Qed.
'''
 _,fs=read_program(source);by={f[0]:(i,f)for i,f in enumerate(fs)}
 from front_name_level_frames_checker import calls
 for stem in ['apply_nnum','apply_level']:
  names=sorted(calls(by[stem][1][3]));idx=by[stem][0]
  # The imported wrapper's footprint already supplies the exact body certificate.
  text+=f'''Theorem checker_{stem}_name_pool_bound fuel args s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{stem}"args s=Ok(values,final)->NamePoolBounded(heap s)->NamePoolBounded(heap final).
Proof.
 intro Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply(call_only_invoke_frame(fun m final=>NamePoolBounded m->NamePoolBounded final){stem}NonExprCalls AguaCheckerSourceProgram fuel "{stem}"AguaCheckerSourceFn{idx:04d} args s values final);
 [auto|intros a b c A B C;exact(B(A C))| |exact checker_{stem}_nonexpr_lookup|exact checker_{stem}_nonexpr_wrapper|exact Run].
 intros name actual before result after Allowed Call;unfold {stem}NonExprCalls in Allowed;rewrite !orb_true_iff in Allowed.
'''
  pattern='Allowed'
  for _ in names[1:]:pattern='['+pattern+'|Allowed]'
  text+=' destruct Allowed as'+pattern+';apply String.eqb_eq in Allowed;subst name.\n'
  for n in names:
   if n in INTERN:text+=f' - exact(checker_{n[7:]}_name_pool_bound fuel actual before result after Call).\n'
   else:text+=f' - exact(id_name_pool_bound _ _ (proj2(checker_front_id_frame "{n}"fuel actual before result after ltac:(vm_compute;tauto)Call))).\n'
  text+=f'Qed.\nPrint Assumptions checker_{stem}_name_pool_bound.\n'
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontNamePoolBounds.v').write_text(text);print('Generated actual numeric-name and level old-slice preservation.')
if __name__=='__main__':main()
