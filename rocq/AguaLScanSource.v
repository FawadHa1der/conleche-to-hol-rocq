(** One-step equations and bounds for the pinned source scanN function.
    The class table has the compiler's exact 256-entry requirement. *)
From Stdlib Require Import Lists.List ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArrayMemory AguaLCompilerLoad AguaLByteCommand.
Import ListNotations X64Words AguaLArrayMemory AguaLCompilerLoad AguaLByteCommand.
Open Scope Z_scope.
Set Implicit Arguments.
Module AguaLScanSource.
Lemma skipn_lookup A (xs:list A) j v : nth_error xs j=Some v ->
  exists rest,skipn j xs=v::rest /\ skipn (Datatypes.S j) xs=rest.
Proof.
  revert xs; induction j as [|j IH]; intros [|x xs] E; cbn [nth_error] in E; try discriminate.
  - inversion E; subst x; exists xs; split; reflexivity.
  - apply IH in E; exact E.
Qed.
Lemma getZ_skipZ A (xs:list A) i v : AguaL.getZ xs i=Some v ->
  exists rest,AguaL.skipZ xs i=v::rest /\ AguaL.skipZ xs (i+1)=rest.
Proof.
  intro E; pose proof (@getZ_bound A xs i v E) as Bound.
  destruct (@skipn_lookup A xs (Z.to_nat i) v (@getZ_index A xs i v E)) as [rest [Head Tail]].
  exists rest; rewrite <-(Z2Nat.id i ltac:(lia)) at 1; rewrite skipZ_nat; split; [exact Head|].
  replace (i+1) with (Z.of_nat (Datatypes.S (Z.to_nat i))) by (rewrite Nat2Z.inj_succ,Z2Nat.id by lia; lia).
  rewrite skipZ_nat; exact Tail.
Qed.
Lemma scanN_done bs classes i : AguaL.scanN bs classes i i=i.
Proof. unfold AguaL.scanN; destruct (AguaL.skipZ bs i); cbn [AguaL.scanTail]; rewrite ?Z.ltb_irrefl; reflexivity. Qed.
Lemma scanN_step bs classes i e b : i<e -> AguaL.getZ bs i=Some b ->
  AguaL.scanN bs classes i e=
    if Z.eqb (UB (AguaL.getD (B 0) classes (UB b))) 0 then AguaL.scanN bs classes (i+1) e else i.
Proof.
  intros Bound Read; destruct (@getZ_skipZ byte bs i b Read) as [rest [Head Tail]].
  unfold AguaL.scanN; rewrite Head; cbn [AguaL.scanTail]; rewrite (proj2 (Z.ltb_lt i e) Bound),Tail; reflexivity.
Qed.
Lemma scan_class_defined (classes:list byte) b : List.length classes=256%nat ->
  exists value,AguaL.getZ classes (UB b)=Some value.
Proof. intro Length; apply getZ_exists_bound; rewrite Length; pose proof (UB_range b); lia. Qed.
Lemma scanTail_bounds bs classes i e : i<=e -> i<=AguaL.scanTail bs classes i e<=e.
Proof.
  revert i; induction bs as [|b bs IH]; intros i Bound; cbn [AguaL.scanTail]; [lia|].
  destruct (i<?e) eqn:Go; [apply Z.ltb_lt in Go|lia].
  destruct (UB (AguaL.getD (B 0) classes (UB b))=?0); [pose proof (IH (i+1) ltac:(lia)); lia|lia].
Qed.
Lemma scanN_bounds bs classes i e : i<=e -> i<=AguaL.scanN bs classes i e<=e.
Proof. apply scanTail_bounds. Qed.
Print Assumptions scanN_step.
Print Assumptions scanN_bounds.
End AguaLScanSource.
