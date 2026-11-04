(** All actual tailCode selector checks, and equality to the concrete
    argument/fuel/frame-release/JMP instruction sequence. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64 X64Parse AguaL AguaLCompileContext AguaLCompileValues AguaLCompileFunction AguaLCallArguments AguaLCallFuel.
Import ListNotations X64 X64Parse AguaLCompileContext AguaLCompileValues AguaLCompileFunction AguaLCallArguments AguaLCallFuel.
Set Implicit Arguments.
Module AguaLTailCodeFacts.
Theorem tail_call_parts c xs f args es code : tailCode c (AguaL.Call xs f args) (AguaL.Return es)=Some code ->
  exists F,tailFrame c=Some F /\ retVars es xs=true /\ nodupNat xs=true /\ List.length xs=resultCount c /\
    (resultCount c<=functionResults c f)%nat /\ registerArguments args=true /\
    code=callPrefix c args++releaseFrame F++[Instruction (Jump (functionLabel f))].
Proof.
  cbn [tailCode]; destruct (tailFrame c) as [F|] eqn:Frame; [|discriminate].
  destruct (retVars es xs && nodupNat xs && (List.length xs=?resultCount c) &&
    (resultCount c<=?functionResults c f) && (List.length args<=?List.length argRegs))%nat eqn:Selected; [|discriminate].
  intro Code; injection Code as Code; subst code; rewrite !andb_true_iff,Nat.eqb_eq,!Nat.leb_le in Selected.
  destruct Selected as [[[[Vars Unique] Length] Count] Small].
  assert (Mode:registerArguments args=true) by (unfold registerArguments; apply Nat.leb_le,Small).
  exists F; repeat split; try assumption.
  unfold callPrefix,prepareCall,releaseFrame; rewrite Mode; rewrite <-!app_assoc; reflexivity.
Qed.
Print Assumptions tail_call_parts.
End AguaLTailCodeFacts.
