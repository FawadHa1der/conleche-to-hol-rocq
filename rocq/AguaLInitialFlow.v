(** Function entry starts with the upstream default [some empty] fact map.
    Finite table-minimum metadata is interpreted as concrete array lengths,
    supplying the remaining arithmetic part of optimized-check soundness. *)
From Stdlib Require Import Lists.List NArith.NArith ZArith.ZArith micromega.Lia.
From ConLeche Require Import AguaL AguaLBce AguaLBceFacts AguaLBceConnect AguaLCompileContext AguaLCompileFunction
  AguaLTable AguaLFlowState.
Import ListNotations AguaLBce AguaLBceFacts AguaLBceConnect AguaLCompileContext AguaLCompileFunction AguaLTable AguaLFlowState.
Set Implicit Arguments.
Module AguaLInitialFlow.
Definition MinimumTable t l := forall a n,In (arrayCode a,n) (mins t) ->
  (n<=List.length (AguaL.words (AguaL.heap l) a))%nat.
Lemma lookupMinimum_bound key entries bound :
  (forall n,In (key,n) entries -> (n<=bound)%nat) -> (lookupMinimum key entries<=bound)%nat.
Proof.
  induction entries as [|[k v] entries IH]; cbn [lookupMinimum]; intro Bounds; [lia|].
  destruct (N.eqb key k) eqn:Eq.
  - apply N.eqb_eq in Eq; subst k; apply Bounds; left; reflexivity.
  - apply IH; intros n Member; apply Bounds; right; exact Member.
Qed.
Theorem minimum_table_bound t l a : MinimumTable t l -> (min64 t a<=List.length (AguaL.words (AguaL.heap l) a))%nat.
Proof. intro Minimum; unfold min64; apply lookupMinimum_bound,Minimum. Qed.
Theorem minimum_table_context c t l : tab c=projectTable t -> MinimumTable t l -> MinimumFacts (genContext c) l.
Proof.
  intros Table Minimum a; change (Z.of_nat (tMinimum (tab c) a)<=Z.of_nat (List.length (AguaL.words (AguaL.heap l) a)))%Z.
  rewrite Table; apply Nat2Z.inj_le; apply minimum_table_bound,Minimum.
Qed.
Theorem function_context_initial_facts table defaultResults results stacks f fd :
  boundsFacts (functionContext table defaultResults results stacks f fd)=Some empty.
Proof. reflexivity. Qed.
Theorem function_context_initial_flow t results stacks f fd l : MinimumTable t l ->
  FlowState (functionContext (projectTable t) (nres t) results stacks f fd) l.
Proof.
  intro Minimum; split.
  - rewrite function_context_initial_facts; apply holds_empty.
  - eapply minimum_table_context; [reflexivity|exact Minimum].
Qed.
Print Assumptions function_context_initial_flow.
End AguaLInitialFlow.
