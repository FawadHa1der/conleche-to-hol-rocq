(** An adaptive choice between two thresholds. Once a high test succeeds,
    the remaining task reduces to low tests on the current and unvisited
    keys and one point. Earlier high failures have ruled out the
    corresponding low tests. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import SemanticModel.
From Joint Require Import HiddenModel.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Abbreviation val := vlevel_eval.

Lemma some_cons {X:Type} (P:X->Prop) x xs :
  (exists y, In y (x::xs) /\ P y) <-> P x \/ (exists y, In y xs /\ P y).
Proof.
  split.
  - intros (y & [<-|m] & ok);[now left|right;now exists y].
  - intros [ok|(y & m & ok)];[exists x|exists y];split;auto using in_eq,in_cons.
Qed.

(** Ignore the remaining answers when the first test suffices. *)
Fixpoint accept (n:nat) : machine n :=
  match n with
  | 0 => stop true
  | S k => query [] (fun _=>accept k)
  end.

Lemma accepted n u : run (accept n) u=true.
Proof. induction n;[reflexivity|exact IHn]. Qed.

Lemma scan qs b n : length qs<=n ->
  exists a:machine n, forall u,
    run a u=true <-> exists xs, In xs qs /\ val xs u<=b.
Proof.
  intro le. induction le as [|n le [a ok]].
  - induction qs as [|xs qs [a ok]].
    + exists (stop false). intros u. split;[discriminate|intros (x & [] & _)].
    + exists (query xs (fun x=>if x<=?b then accept (length qs) else a)).
      intro u. cbn [run]. rewrite (some_cons (fun ys=>val ys u<=b)).
      destruct (Nat.leb_spec (val xs u) b) as [yes|no].
      * rewrite accepted. tauto.
      * rewrite ok. intuition lia.
  - exists (query [] (fun _=>a)). exact ok.
Qed.

Lemma fallback b point last extra :
  exists a:machine (length extra+1), forall u,
    (val last u<=b -> val point u<=b) ->
    (run a u=true <->
      ((exists xs, In xs extra /\ val xs u<=S b) /\ val point u<=b) \/ val last u<=b).
Proof.
  induction extra as [|xs extra [a ok]].
  - exists (query last (fun x=>stop (x<=?b))). intros u _. cbn [run].
    rewrite Nat.leb_le. split;[now right|intros [[(x & [] & _) _]|yes];assumption].
  - destruct (@scan [point] b (length extra+1) ltac:(cbn;lia)) as [hit found].
    exists (query xs (fun x=>if x<=?S b then hit else a)).
    intros u live. cbn [run]. rewrite (some_cons (fun ys=>val ys u<=S b)).
    destruct (Nat.leb_spec (val xs u) (S b)) as [yes|no].
    + rewrite found,(some_cons (fun ys=>val ys u<=b)).
      assert (empty : ~(exists ys, In ys [] /\ val ys u<=b)) by (intros (y & [] & _)).
      tauto.
    + rewrite (ok u live). intuition lia.
Qed.

Theorem decide {X:Type} (qs:list X) (hi lo:X->list nat) (b:nat)
    (point last:list nat) (extra:list (list nat)) :
  1<=length extra ->
  exists a:machine (length qs + length extra + 1), forall u,
    (forall i, In i qs -> val (lo i) u<=b -> val (hi i) u<=S b) ->
    (val last u<=b -> val point u<=b) ->
    (run a u=true <->
       (exists i, In i qs /\ val (lo i) u<=b) \/
       ((exists i, In i qs /\ val (hi i) u<=S b) /\ val point u<=b) \/
       ((exists xs, In xs extra /\ val xs u<=S b) /\ val point u<=b) \/
       val last u<=b).
Proof.
  intro room. induction qs as [|i qs [a ok]].
  - destruct (fallback b point last extra) as [a ok]. exists a. intros u _ live.
    rewrite (ok u live). split;[tauto|].
    intros [(x & [] & _)|[[(x & [] & _) _]|yes]];assumption.
  - destruct (@scan (point::map lo (i::qs)) b (length qs + length extra + 1)
      ltac:(rewrite length_cons,length_map,length_cons;lia)) as [hit found].
    exists (query (hi i) (fun x=>if x<=?S b then hit else a)).
    intros u weak live. cbn [run].
    rewrite (some_cons (fun j=>val (lo j) u<=b)),(some_cons (fun j=>val (hi j) u<=S b)).
    destruct (Nat.leb_spec (val (hi i) u) (S b)) as [yes|no].
    + rewrite found,(some_cons (fun xs=>val xs u<=b)).
      assert (mapped : (exists xs, In xs (map lo (i::qs)) /\ val xs u<=b) <->
        (exists j, In j (i::qs) /\ val (lo j) u<=b)).
      { split.
        - intros (xs & m & good). apply in_map_iff in m as (j & <- & m). now exists j.
        - intros (j & m & good). exists (lo j). split;[now apply in_map|assumption]. }
      rewrite mapped,(some_cons (fun j=>val (lo j) u<=b)). tauto.
    + rewrite (ok u (fun j m=>weak j (or_intror m)) live).
      specialize (weak i (or_introl eq_refl)). intuition lia.
Qed.

Print Assumptions accepted.
Print Assumptions scan.
Print Assumptions fallback.
Print Assumptions decide.
