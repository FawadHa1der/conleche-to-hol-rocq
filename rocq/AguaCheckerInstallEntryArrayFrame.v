From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLProtectedArray AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLProtectedArray.
Open Scope string_scope.
Unset Implicit Arguments.
Definition checkerInstallEntryFrameNames:=["bm_clear";"ct_clear";"cv_clear";"de_clear";"flush_caches";"fm_clear";"if_clear";"in_clear";"io_clear";"iw_reset";"lf_clear";"lq_clear";"lsq_clear";"rr_clear";"scratch_enter";"scratch_reset";"tbl_cnt";"wc_clear";"wh_clear";"wk_clear"].
Definition checkerInstallEntryFrameCalls name:=existsb(String.eqb name)checkerInstallEntryFrameNames.
Theorem checker_install_entry_array67_safe:
 arrayProgramSafeb 67 checkerInstallEntryFrameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Theorem checker_install_entry_array128_safe:
 arrayProgramSafeb 128 checkerInstallEntryFrameCalls AguaCheckerSourceProgram=true.
Proof. vm_compute;reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram exec invoke.
Theorem checker_install_entry_arrays name fuel arguments s values final:
 In name ["tbl_cnt";"flush_caches";"scratch_enter";"iw_reset"]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name arguments s=Ok(values,final)->
 words(heap final)(tier0 67)=words(heap s)(tier0 67)/\
 words(heap final)(tier0 128)=words(heap s)(tier0 128).
Proof.
 intros Selected Run;assert(Allowed:checkerInstallEntryFrameCalls name=true).
 { destruct Selected as[<-|[<-|[<-|[<-|Impossible]]]];try contradiction;vm_compute;reflexivity. }
 split.
 - exact(call_array_preserved 67 checkerInstallEntryFrameCalls AguaCheckerSourceProgram fuel name arguments s values final
   (array_program_closed 67 checkerInstallEntryFrameCalls AguaCheckerSourceProgram checker_install_entry_array67_safe)
   Allowed Run(tier0 67)eq_refl).
 - exact(call_array_preserved 128 checkerInstallEntryFrameCalls AguaCheckerSourceProgram fuel name arguments s values final
   (array_program_closed 128 checkerInstallEntryFrameCalls AguaCheckerSourceProgram checker_install_entry_array128_safe)
   Allowed Run(tier0 128)eq_refl).
Qed.
Theorem checker_install_entry_pin_reads name fuel arguments s values final:
 In name ["tbl_cnt";"flush_caches";"scratch_enter";"iw_reset"]->
 invoke AguaCheckerSourceProgram(exec AguaCheckerSourceProgram fuel)name arguments s=Ok(values,final)->
 forall index,readWord(heap final)(tier0 128)index=readWord(heap s)(tier0 128)index.
Proof.
 intros Selected Run index;unfold readWord;rewrite(proj2(checker_install_entry_arrays name fuel arguments s values final Selected Run));reflexivity.
Qed.
Print Assumptions checker_install_entry_arrays.
Print Assumptions checker_install_entry_pin_reads.
