(** Discharged append contracts for the actual zero/anonymous node schemas. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaNullaryFind AguaLArenaAppendContracts.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaHandle AguaLArenaSchema
  AguaLArenaSlots AguaLArenaTable AguaLArenaRelation AguaLArenaNullaryFind AguaLArenaAppendContracts.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaNullaryAppend.
Definition NullaryStore A D k s m on persistent scratch :=
  StoreRelation A D k s (fun _ _=>true) (fun _ _ _ _=>True) (fun _ _ _=>nullaryHash)
    (fun _ _ _ key=>key=W 0) m on persistent scratch.
Theorem nullary_eq_law A (key:A) : (forall a,a=key) -> EqbLaw (fun (_ _:A)=>true).
Proof. intros Unique a b; split; [intro; rewrite (Unique a),(Unique b); reflexivity|intros; reflexivity]. Qed.
Theorem nullary_record_frame A s :
  RecordFrame A s (fun _ _ _ _=>True) (fun _ _ _=>nullaryHash).
Proof. intros m m' t i Outside Fields; split; [auto|reflexivity]. Qed.
Theorem nullary_key_frame s : KeyFrame s (fun _ _ _=>nullaryHash) (fun _ _ _ key=>key=W 0).
Proof. intros m m' t i Fields Hash key Same; exact Same. Qed.
Theorem nullary_new_record A s m vs (key:A) :
  NewRecord A s (fun _ _ _ _=>True) (fun _ _ _=>nullaryHash) (fun _ _ _ key=>key=W 0)
    m vs key nullaryHash (W 0).
Proof. intros t j T Room Closed; repeat split; reflexivity. Qed.
Local Opaque U W.
Theorem nullary_missing_count A D k s m t tb (key:A) : (forall a,a=key) ->
  NullaryTier A D k s m t tb -> find (fun _ _=>true) tb key=None -> count s m t=W 0.
Proof.
  intros Unique [Count [Cap [Room [Records [Forward Rest]]]]] Miss.
  assert (Empty:nodes tb=[]).
  { destruct (nodes tb) as [|a rest] eqn:Nodes; [reflexivity|].
    assert (At:nth_error (nodes tb) (Z.to_nat (U (W 0)))=Some a).
    { rewrite Nodes,zero_unsigned; reflexivity. }
    rewrite Nodes in At; pose proof (Forward (W 0) a At) as Found; rewrite (Unique a),Miss in Found; discriminate. }
  apply U_injective; rewrite Count,Empty,zero_unsigned; reflexivity.
Qed.
Print Assumptions nullary_missing_count.
End AguaLArenaNullaryAppend.
