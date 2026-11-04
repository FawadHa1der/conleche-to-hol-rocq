(** Tail-continuation transport through already executed statement code.
    The return-address byte cell is the same because SPost preserves RSP. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import X64Words X64 X64Layout AguaL AguaLCompileContext AguaLResultsContract AguaLPhysicalReturn
  AguaLStatementPost AguaLStatementContract.
Import X64Words X64 X64Layout AguaLCompileContext AguaLResultsContract AguaLPhysicalReturn AguaLStatementPost AguaLStatementContract.
Set Implicit Arguments.
Module AguaLStatementTail.
Lemma result_out_context c c' vs u : tab c'=tab c -> resultCount c'=resultCount c -> ResultOut c' vs u -> ResultOut c vs u.
Proof.
  intros Tab Count [Len Values]; split; [rewrite <-Count; exact Len|].
  intros j J; specialize (Values j ltac:(rewrite Count; exact J)); unfold ResultAt,resultAddr in *; rewrite Tab in Values; exact Values.
Qed.
Theorem statement_tail_forward G c c' F budget d u R R' prog (h:Host prog) kend K :
  StatementConts G c F budget d R h kend K -> tailFrame c'=tailFrame c -> tab c'=tab c -> resultCount c'=resultCount c ->
  SPost G F d u -> (forall vs l',R'=AguaL.Ok (AguaL.Returned vs,l') -> R=AguaL.Ok (AguaL.Returned vs,l')) ->
  forall Fw,tailFrame c'=Some Fw -> Fw=F /\ forall vs l' v ra,
    R'=AguaL.Ok (AguaL.Returned vs,l') -> AguaLPhysicalMemory.AguaLPhysicalMemory.MemRel G (AguaL.heap l') (dmem v) ->
    TPost G F u v -> ResultOut c' vs v -> load 8 (dmem v) (AguaLPhysicalLayout.AguaLPhysicalLayout.address (frameTop u F))=Some (U ra) ->
    Eventually (hostExecutable h) K (State v ra).
Proof.
  intros Conts Tail Tab Count Post Map Fw Found; rewrite Tail in Found; destruct (statement_tail Conts Found) as [Size Exit]; split; [exact Size|].
  intros vs l' v ra Run Memory TPost Result Addr; eapply Exit; [apply Map,Run|exact Memory|eapply spost_trans_t; eauto|
    eapply result_out_context; eauto|rewrite (spost_top Post) in Addr; exact Addr].
Qed.
Print Assumptions statement_tail_forward.
End AguaLStatementTail.
