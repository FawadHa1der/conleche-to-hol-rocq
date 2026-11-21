#!/usr/bin/env python3
"""Bind original capability and constant-value installation to the pinned program."""
import argparse,hashlib
from pathlib import Path
from embed_checker import read_program
from grow_clear_checker import ROOT,SOURCE_SHA
TEXT=r'''
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductiveCapsCode AguaLFrontInductiveCapsLayout AguaLFrontInductiveCvCode AguaLFrontInductiveCvPrefix
 AguaCheckerSourceProgram AguaCheckerFrontDeclCv @PARTS@.
Import ListNotations X64Words AguaL AguaLFrontInductivePermanentOwnership AguaLFrontInductivePermanentWords
 AguaLFrontInductiveCapsCode AguaLFrontInductiveCapsLayout AguaLFrontInductiveCvCode AguaLFrontInductiveCvPrefix.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Theorem checker_inductive_caps_definition:AguaCheckerSourceFn@CAPS@=exactIndCaps.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_caps_lookup:lookup AguaCheckerSourceProgram "ind_caps"=Some exactIndCaps.
Proof. rewrite <-checker_inductive_caps_definition;vm_compute;reflexivity. Qed.
Theorem checker_inductive_cv_definition:AguaCheckerSourceFn@CV@=exactIndCv "name_get" "expr_get" "lp_put".
Proof. vm_compute;reflexivity. Qed.
Theorem checker_inductive_cv_lookup:lookup AguaCheckerSourceProgram "ind_cv"=Some(exactIndCv "name_get" "expr_get" "lp_put").
Proof. rewrite <-checker_inductive_cv_definition;vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke U W add.
Theorem checker_inductive_caps_layout fuel s base returned final:
 PermanentOwned(heap s)base(W 15)->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)"ind_caps"[base]s=Ok(returned,final)->
 returned=[W 0]/\locals final=locals s/\PermanentPreserved(heap s)(heap final)base(W 15)/\CapsStored(heap final)base.
Proof. apply ind_caps_layout;exact checker_inductive_caps_lookup. Qed.
Theorem checker_inductive_cv_prefix fuel s q n ps ty returned final:
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"ind_cv"[q;n;ps;ty]s=Ok(returned,final)->
 exists nh th base count loaded,
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram(Datatypes.S fuel))"decl_cv"[n;ps;ty]s=Ok([nh;th;base;count],loaded)/\
 returned=[W 0]/\final=State(permanentWords(heap loaded)q 0[nh;add base(W 1);count;th])(locals loaded).
Proof. apply ind_cv_prefix with(nameGet:="name_get")(exprGet:="expr_get")(paramPut:="lp_put");
 [exact checker_inductive_cv_lookup|exact checker_decl_cv_lookup]. Qed.
Print Assumptions checker_inductive_caps_layout.
Print Assumptions checker_inductive_cv_prefix.
'''
def main():
 p=argparse.ArgumentParser(description=__doc__);p.add_argument('output',type=Path);a=p.parse_args()
 source=ROOT/'con-agua-hol-light/artifact/staged/checker.prog'
 if hashlib.sha256(source.read_bytes()).hexdigest()!=SOURCE_SHA:raise ValueError('pinned source changed')
 _,functions=read_program(source)
 indexes={key:next(i for i,f in enumerate(functions)if f[0]==name)for key,name in [('CAPS','ind_caps'),('CV','ind_cv')]}
 text=TEXT.replace('@PARTS@',' '.join(f'AguaCheckerSourcePart{i//32:03d}'for i in sorted(set(indexes.values()))))
 for key,index in indexes.items():text=text.replace('@'+key+'@',f'{index:04d}')
 a.output.mkdir(parents=True,exist_ok=True);(a.output/'AguaCheckerFrontInductivePermanentEntries.v').write_text(text)
 print('Generated exact original capability layout and permanent constant-value prefix correspondence.')
if __name__=='__main__':main()
