(** Price cuts do not require sorting the declarations. Redirect
    expensive rows to the identity, keeping every index in place. *)
From Stdlib Require Import List Arith Bool Lia.
From Joint Require Import ComposeData.
From Slots Require Import Implement.
Import ListNotations.
Set Implicit Arguments.
Local Unset Lia Cache.

Fixpoint bill (gs:graph) a :=
  match gs with
  | []=>0
  | w::gs=>bill gs a + if S (pay (scores gs) w)<=?a then length w else 0
  end.

Lemma total gs t : bill gs t<=expense gs.
Proof.
  induction gs as [|w gs ih];[reflexivity|].
  cbn [bill]. unfold expense in *. cbn [fold_right map]. destruct (_<=?_);lia.
Qed.

Lemma mono gs a b : a<=b -> bill gs a<=bill gs b.
Proof.
  intro le. induction gs as [|w gs ih];[constructor|].
  cbn [bill]. destruct (Nat.leb_spec (S (pay (scores gs) w)) a),(Nat.leb_spec (S (pay (scores gs) w)) b);lia.
Qed.

Lemma strict gs a b : 1<b -> a<b -> In b (scores gs) -> bill gs a<bill gs b.
Proof.
  intros big lt. induction gs as [|w gs ih];[contradiction|].
  cbn [scores bill]. rewrite in_app_iff. intros [old|[eq|[]]].
  - specialize (ih old). destruct (Nat.leb_spec (S (pay (scores gs) w)) a),(Nat.leb_spec (S (pay (scores gs) w)) b);lia.
  - pose proof (@mono gs a b ltac:(lia)).
    rewrite eq, Nat.leb_refl, (proj2 (Nat.leb_gt b a) lt).
    destruct w;[cbn [pay] in eq|cbn [length]];lia.
Qed.

Definition keep (s t:list nat) a := forall j,nth j s 0<=a -> nth j t 0=nth j s 0.

Lemma paid s t a w : keep s t a -> pay s w<=a -> pay t w=pay s w.
Proof.
  intro sub. induction w as [|i w ih];[reflexivity|].
  cbn [pay]. intro bound. rewrite (sub i ltac:(lia)),ih by lia. reflexivity.
Qed.

Lemma snoc s t a x y : keep s t a -> length s=length t ->
  (x<=a -> y=x) -> keep (s++[x]) (t++[y]) a.
Proof.
  intros old size next j. destruct (lt_dec j (length s)).
  - rewrite !app_nth1 by lia. apply old.
  - rewrite !app_nth2 by lia. rewrite <-size. destruct (j-length s) as [|[|tail]];[exact next|reflexivity|reflexivity].
Qed.

Theorem mask gs a : valid gs -> exists ys,valid ys /\ length ys=length gs /\
  expense ys=bill gs a /\ keep (scores gs) (scores ys) a.
Proof.
  induction gs as [|w gs ih].
  - intros _. exists []. repeat split.
  - intros [vis good]. destruct (ih good) as (ys & ok & len & cost & same).
    assert (width:length (scores gs)=length (scores ys)) by now rewrite !scores_length,len.
    cbn [bill]. destruct (Nat.leb_spec (S (pay (scores gs) w)) a) as [lo|hi].
    + exists (w::ys). split;[split;[now rewrite len|assumption]|].
      split;[cbn [length];congruence|]. split.
      * unfold expense in *. cbn [fold_right map]. lia.
      * apply snoc;[assumption|assumption|]. intros _. f_equal. exact (@paid _ _ _ w same ltac:(lia)).
    + exists ([]::ys). split;[split;[constructor|assumption]|].
      split;[cbn [length];congruence|]. split.
      * change (expense ys=bill gs a+0). lia.
      * cbn [scores]. apply snoc;[assumption|assumption|intro bad;exfalso;exact (Nat.lt_irrefl _ (Nat.lt_le_trans _ _ _ hi bad))].
Qed.

Theorem cut gs a : valid gs -> In a (scores gs) ->
  exists ys,valid ys /\ expense ys=bill gs a /\ In a (scores ys).
Proof.
  intros good hit. destruct (@mask gs a good) as (ys & ok & len & price & same).
  exists ys. split;[assumption|]. split;[assumption|].
  destruct (In_nth _ _ 0 hit) as (i & lt & found).
  rewrite <-found,<-same by lia. apply nth_In. rewrite scores_length,len. now rewrite scores_length in lt.
Qed.

Print Assumptions total.
Print Assumptions mono.
Print Assumptions strict.
Print Assumptions paid.
Print Assumptions snoc.
Print Assumptions mask.
Print Assumptions cut.
