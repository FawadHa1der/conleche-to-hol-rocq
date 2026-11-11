(** Injective renaming preserves source memory and mapped local updates;
    callee locals retain their actual unrenamed calling convention. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From ConLeche Require Import X64Words AguaL AguaLMapSource.
Import ListNotations X64Words AguaL AguaLMapSource.
Unset Implicit Arguments.
Module AguaLMapState.
Definition Injective (f:nat->nat) := forall x y:nat,f x=f y -> x=y.
Theorem renamed_set f s t x v : Injective f -> Renamed f s t -> Renamed f (setLoc s x v) (setLoc t (f x) v).
Proof.
  intros Inj [Heap Loc]; split; [exact Heap|]; intro y; cbn [setLoc locals].
  assert (Eq:Nat.eqb (f y) (f x)=Nat.eqb y x).
  { apply Bool.eq_true_iff_eq; rewrite !Nat.eqb_eq; split; [apply Inj|congruence]. }
  rewrite Eq; destruct (Nat.eqb y x); [reflexivity|apply Loc].
Qed.
Theorem renamed_heap f s t m : Renamed f s t -> Renamed f (setHeap s m) (setHeap t m).
Proof. intros [Heap Loc]; split; [reflexivity|exact Loc]. Qed.
Theorem renamed_sets f s t xs vs : Injective f -> Renamed f s t ->
  Renamed f (setLocs s xs vs) (setLocs t (map f xs) vs).
Proof.
  intros Inj; revert s t vs; induction xs; intros s t vs Rel; cbn [map setLocs]; [exact Rel|].
  apply IHxs,renamed_set; assumption.
Qed.
Definition MapResult A f (r s:result (A*state)) := match r,s with
| Ok (a,x),Ok (b,y)=>a=b /\ Renamed f x y
| Error e,Error g=>e=g|_,_=>False end.
Theorem map_result_ok A f (a:A) s t : Renamed f s t -> MapResult A f (Ok (a,s)) (Ok (a,t)).
Proof. intro Rel; split; [reflexivity|exact Rel]. Qed.
Theorem map_result_bind A B f (r s:result (A*state))
    (k l:A->state->result (B*state)) :
  MapResult A f r s ->
  (forall a x y,Renamed f x y -> MapResult B f (k a x) (l a y)) ->
  MapResult B f (bind r (fun '(a,x)=>k a x)) (bind s (fun '(a,x)=>l a x)).
Proof.
  destruct r as [[a x]|e],s as [[b y]|g]; cbn [MapResult bind]; try contradiction.
  - intros [-> Rel] H; apply H; exact Rel.
  - intros -> H; reflexivity.
Qed.
Theorem map_invoke p k f name vs s t : Renamed f s t ->
  MapResult (list word) f (invoke p k name vs s) (invoke p k name vs t).
Proof.
  intros [Heap Loc]; unfold invoke; rewrite Heap; destruct (lookup p name) as [fd|]; [|reflexivity].
  destruct (k (body fd) (State (heap s) (localsInit vs))) as [[sig last]|err]; cbn [bind MapResult]; [|reflexivity].
  split; [reflexivity|split; [reflexivity|exact Loc]].
Qed.
Print Assumptions map_invoke.
End AguaLMapState.
