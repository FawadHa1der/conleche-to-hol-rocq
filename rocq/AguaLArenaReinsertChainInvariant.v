(** The complete abort-aware displacement chain preserves the reinsertion
    invariant and finishes with its current source slot unmarked. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaGrowUpModel AguaLArenaGrowthFrame
  AguaLArenaGrowthValues AguaLArenaGrowthGeometry AguaLArenaReinsertInvariant
  AguaLArenaReinsertInnerModel AguaLArenaReinsertPlacementInvariant AguaLArenaReinsertNext AguaLArenaReinsertHashPath.
Import X64Words AguaL AguaLArenaGrowUpModel AguaLArenaGrowthFrame AguaLArenaGrowthValues AguaLArenaGrowthGeometry
  AguaLArenaReinsertInvariant AguaLArenaReinsertInnerModel AguaLArenaReinsertPlacementInvariant
  AguaLArenaReinsertNext AguaLArenaReinsertHashPath.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaReinsertChainInvariant.
Local Opaque U W add mul sub.
Theorem inner_fuel_invariant fuel kind a ob n upper bt c KP hs later m0 i e v m mf ef :
  RawLayout a ob n m0 -> U upper<=U n -> U i<U upper -> 0<U n ->
  U bt+U c+1<halfModulus -> GrowthHashOK kind c KP hs ->
  ReinsInv a ob n upper bt c KP hs later m0 m i -> SourceValue a ob i m v ->
  innerFuel fuel kind a n ob bt i e v m=Some (mf,ef) ->
  ReinsInv a ob n upper bt c KP hs later m0 mf i /\ U (upRead mf a ob i)<halfModulus.
Proof.
  intros Layout Upper Range Positive Bound Hash; revert e v m mf ef.
  induction fuel as [|fuel IH]; intros e v m mf ef Inv [Source Done] Run; cbn [innerFuel] in Run.
  - destruct (halfModulus<=?U v) eqn:Marked; [discriminate|].
    apply Z.leb_gt in Marked; inversion Run; subst mf ef; split; [exact Inv|apply Done; exact Marked].
  - destruct (halfModulus<=?U v) eqn:Marked.
    + apply Z.leb_le in Marked; specialize (Source Marked); subst v.
      destruct (eqb e (W 0)); [discriminate|].
      destruct (innerProbe kind a n ob bt i m) as [j|] eqn:Probe; [|discriminate].
      assert (I:U i<U n) by lia.
      destruct (inner_probe_logical_path kind a ob n upper bt c KP hs later m0 m i j Positive I Bound Hash Inv Marked Probe)
        as [J [distance [At [Path Stop]]]].
      assert (NextInv:ReinsInv a ob n upper bt c KP hs later m0
        (fst (innerPlace a ob i j (upRead m a ob i) m)) i).
      { apply reinsert_placement_invariant with (distance:=distance); try assumption.
        intros k K; exact (proj2 (Path k K)). }
      assert (NextLink:SourceValue a ob i (fst (innerPlace a ob i j (upRead m a ob i) m))
        (snd (innerPlace a ob i j (upRead m a ob i) m))).
      { apply reinsert_next with n; try assumption.
        - eapply raw_layout_frame; [exact (reins_frame a ob n upper bt c KP hs later m0 m i Inv)|exact Layout].
        - change (U (sub (upRead m a ob i) markWord)<halfModulus).
          rewrite unmarked_value by exact Marked; pose proof (U_range (upRead m a ob i)); unfold wordModulus,halfModulus in *; lia. }
      eapply IH; [exact NextInv|exact NextLink|exact Run].
    + apply Z.leb_gt in Marked; inversion Run; subst mf ef; split; [exact Inv|apply Done; exact Marked].
Qed.
Theorem inner_chain_invariant kind a ob n upper bt c KP hs later m0 i e m mf ef :
  RawLayout a ob n m0 -> U upper<=U n -> U i<U upper -> 0<U n ->
  U bt+U c+1<halfModulus -> GrowthHashOK kind c KP hs ->
  ReinsInv a ob n upper bt c KP hs later m0 m i ->
  innerChain kind a n ob bt i e (upRead m a ob i) m=Some (mf,ef) ->
  ReinsInv a ob n upper bt c KP hs later m0 mf i /\ U (upRead mf a ob i)<halfModulus.
Proof.
  intros Layout Upper Range Positive Bound Hash Inv Run.
  eapply inner_fuel_invariant; try eassumption; apply source_value_initial.
Qed.
Print Assumptions inner_chain_invariant.
End AguaLArenaReinsertChainInvariant.
