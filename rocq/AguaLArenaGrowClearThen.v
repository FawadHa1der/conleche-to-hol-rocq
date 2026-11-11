(** Successful execution of the actual remaining growth passes through the
    proved clear-prefix state before continuing with sweep/reinsertion. *)
From ConLeche Require Import AguaL AguaLMapSource AguaLMapState AguaLMapExec AguaLArenaSchema
  AguaLArenaRelation AguaLArenaGrowHeadCode AguaLArenaGrowZeroCode AguaLArenaGrowClear AguaLArenaGrowClearMap.
Import AguaL AguaLMapSource AguaLMapState AguaLMapExec AguaLArenaSchema
  AguaLArenaRelation AguaLArenaGrowHeadCode AguaLArenaGrowZeroCode AguaLArenaGrowClear AguaLArenaGrowClearMap.
Unset Implicit Arguments.
Module AguaLArenaGrowClearThen.
Lemma step_sequence_associative p k a b c s :
  step p k (Seq a (Seq b c)) s=step p k (Seq (Seq a b) c) s.
Proof.
  cbn [step]; destruct (step p k a s) as [[signal mid]|err]; cbn [bind]; [|reflexivity].
  destruct signal; cbn [bind]; try reflexivity.
Qed.
Theorem mapped_grow_clear_then p fuel f schema tail s r t : Injective f ->
  TierLayout schema (heap s) (locals s (f 0)) ->
  step p (exec p fuel) (Seq (mapS f (growHead (slotArray schema)))
    (Seq (mapS f (growZeroLoop (slotArray schema))) tail)) s=Ok (r,t) ->
  exists mid,ClearPost schema (pullLocals f s) (pullLocals f mid) /\
    step p (exec p fuel) tail mid=Ok (r,t).
Proof.
  intros Inj Layout Run; rewrite step_sequence_associative in Run.
  change (step p (exec p fuel) (Seq (mapS f (growClear (slotArray schema))) tail) s=Ok (r,t)) in Run.
  cbn [step] in Run.
  destruct (step p (exec p fuel) (mapS f (growClear (slotArray schema))) s) as [[signal mid]|err] eqn:Prefix;
    cbn [bind] in Run; [|discriminate].
  change (exec p (Datatypes.S fuel) (mapS f (growClear (slotArray schema))) s=Ok (signal,mid)) in Prefix.
  destruct (mapped_grow_clear p (Datatypes.S fuel) f schema s signal mid Inj Layout Prefix) as [Signal Post].
  subst signal; exists mid; split; assumption.
Qed.
Print Assumptions mapped_grow_clear_then.
End AguaLArenaGrowClearThen.
