(** Exact upstream TmpFit: zero temporary demand imposes no allocated-frame
    requirement. This matters for frameless, register-allocated leaves. *)
From Stdlib Require Import ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLCompileContext AguaLCompilerWF AguaLWFReads.
Import X64Words AguaLCompileContext AguaLCompilerWF AguaLWFReads.
Open Scope nat_scope.
Set Implicit Arguments.
Module AguaLTemporaryFit.
Definition TmpFit nl F first count := count=0 \/ nl+first+count<=F.
Definition SlotFit c F := forall x,x<localsCount c -> lookupAlloc x (allocation c)=None -> x<F.
Definition LocalsFit c := (8*Z.of_nat (localsCount c)<=wordModulus)%Z.
Lemma tmp_fit_zero nl F first : TmpFit nl F first 0.
Proof. left; reflexivity. Qed.
Lemma tmp_fit_mono nl F first count count' : TmpFit nl F first count -> count'<=count -> TmpFit nl F first count'.
Proof. unfold TmpFit; lia. Qed.
Lemma tmp_fit_le nl F first count : TmpFit nl F first count -> 0<count -> nl+first+count<=F.
Proof. unfold TmpFit; lia. Qed.
Lemma tmp_fit_subrange nl F first count next size : TmpFit nl F first count -> first<=next -> next+size<=first+count -> TmpFit nl F next size.
Proof. unfold TmpFit; lia. Qed.
Lemma slot_fit_full c F : localsCount c<=F -> SlotFit c F.
Proof. unfold SlotFit; intros; lia. Qed.
Theorem function_wf_locals_fit p t fd c : functionWF p t fd=true -> localsCount c=AguaL.nlocals fd -> LocalsFit c.
Proof. intros WF NL; unfold LocalsFit; rewrite NL; exact (proj2 (@functionWF_frame_fits p t fd WF)). Qed.
Print Assumptions function_wf_locals_fit.
End AguaLTemporaryFit.
