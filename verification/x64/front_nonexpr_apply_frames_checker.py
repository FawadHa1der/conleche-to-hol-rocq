#!/usr/bin/env python3
"""Compose actual level and name wrappers from already proved callee footprints."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
from front_name_level_frames_checker import calls
CONFIG=[('NNum','apply_nnum'),('NStr','apply_nstr'),('Level','apply_level')]
INTERN={'intern_succ':'Succ','intern_max':'Max','intern_imax':'IMax','intern_param':'Param','intern_nnum':'NNum','intern_nstr':'NStr'}
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,fs=read_program(source);by={f[0]:(i,f)for i,f in enumerate(fs)};a.output.mkdir(parents=True,exist_ok=True)
 for cap,stem in CONFIG:
  idx,fd=by[stem];names=sorted(calls(fd[3]));mods=' '.join('AguaCheckerFront'+INTERN[n]+'NonExprFrame'for n in names if n in INTERN)
  text=f'''(** Every actual {stem} wrapper call preserves complete expression resources.
    Callee contracts are the proved original interner and ID-write footprints. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From ConLeche Require Import AguaL AguaLFirstCallAccepted AguaLCallOnlyFrame AguaLFrontIdFrame AguaLFrontNonExprFrame
 AguaCheckerSourceProgram AguaCheckerSourcePart{idx//32:03d} AguaCheckerFrontIdEffects {mods}.
Import ListNotations AguaL AguaLFirstCallAccepted AguaLCallOnlyFrame AguaLFrontIdFrame AguaLFrontNonExprFrame.
Open Scope string_scope.
Unset Implicit Arguments.
Definition {stem}NonExprCalls name:='''+'||'.join(f'String.eqb name "{n}"'for n in names)+'.\n'
  text+=f'''Theorem checker_{stem}_nonexpr_lookup:lookup AguaCheckerSourceProgram "{stem}"=Some AguaCheckerSourceFn{idx:04d}.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_{stem}_nonexpr_wrapper:callOnlyb {stem}NonExprCalls(body AguaCheckerSourceFn{idx:04d})=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_{stem}_nonexpr_frame fuel args s values final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"{stem}"args s=Ok(values,final)->NonExprFrame(heap s)(heap final).
Proof.
 intro Run;destruct fuel as[|fuel];[exfalso;exact(invoke_zero_rejected _ _ _ _ _ _ Run)|].
 apply(call_only_invoke_frame NonExprFrame {stem}NonExprCalls AguaCheckerSourceProgram fuel "{stem}"AguaCheckerSourceFn{idx:04d} args s values final);
 [intro m;apply nonexpr_id_frame,front_id_frame_refl|exact nonexpr_frame_trans| |exact checker_{stem}_nonexpr_lookup|exact checker_{stem}_nonexpr_wrapper|exact Run].
 intros name actual before result after Allowed Call;unfold {stem}NonExprCalls in Allowed;rewrite !orb_true_iff in Allowed.
'''
  pattern='Allowed'
  for _ in names[1:]:pattern='['+pattern+'|Allowed]'
  text+=' destruct Allowed as'+pattern+';apply String.eqb_eq in Allowed;subst name.\n'
  for n in names:
   if n in INTERN:text+=f' - exact(checker_{n[7:]}_nonexpr_frame fuel actual before result after Call).\n'
   else:text+=f' - apply nonexpr_id_frame;exact(proj2(checker_front_id_frame "{n}"fuel actual before result after ltac:(vm_compute;tauto)Call)).\n'
  text+=f'Qed.\nPrint Assumptions checker_{stem}_nonexpr_frame.\n'
  (a.output/f'AguaCheckerFront{cap}ApplyNonExpr.v').write_text(text);print(stem,','.join(names))
if __name__=='__main__':main()
