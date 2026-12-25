(** Serialization preserves arbitrary batches, including branches of
    different lengths. The final branch fills unused capacity with
    ignored empty probes, even after impossible replies. *)
From Stdlib Require Import List Arith Lia Bool.
From LeanPort Require Import SemanticModel.
From Joint Require Import SharedLevel HiddenModel WindowCount WinnerHeight JointDeepBounds.
From Joint Require PeakStatic PeakMachine JointBoth SignalCap RangeTotal Phases.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
Local Unset Lia Cache.
Local Abbreviation answer := PeakStatic.answer.

Fixpoint stage n (xs:list (list nat)) (f:forall i:nat,list nat->machine i) : machine n :=
  match n with
  | 0=>f 0 []
  | S j=>match xs with
    | []=>f (S j) []
    | x::tail=>query x (fun r=>stage j tail (fun i rs=>f i (r::rs)))
    end
  end.

Lemma plays n xs f u : length xs<=n ->
  run (stage n xs f) u=run (f (n-length xs) (answer xs u)) u.
Proof.
  revert xs f. induction n as [|j ih];intros [|x xs] f small;
    cbn [stage run answer map length Nat.sub] in *;try reflexivity;try lia.
  now apply ih,Nat.succ_le_mono.
Qed.

Lemma fits H n xs (f:forall i:nat,list nat->machine i) : length xs<=n -> bounded H xs ->
  (forall rs,legal H (f (n-length xs) rs)) -> legal H (stage n xs f).
Proof.
  revert xs f. induction n as [|j ih];intros [|x xs] f small safe ok;
    cbn [stage legal length Nat.sub] in *;try apply ok;try lia.
  inversion safe;subst. split;[assumption|]. intro r.
  apply ih;[lia|assumption|intro rs;apply ok].
Qed.

Definition serial n xs ys zs read :=
  stage n xs (fun i rs=>stage i (ys rs) (fun j ss=>
    stage j (zs rs ss) (fun m ts=>PeakMachine.ignore m (read rs ss ts)))).

Section Protocol.
Variables (n H:nat) (xs:list (list nat)) (ys:list nat->list (list nat))
  (zs:list nat->list nat->list (list nat)) (read:list nat->list nat->list nat->bool).
Hypothesis first:bounded H xs.
Hypothesis next:forall rs,bounded H (ys rs).
Hypothesis last:forall rs ss,length xs+length (ys rs)+length (zs rs ss)<=n /\ bounded H (zs rs ss).

Lemma replay u :
  let rs:=answer xs u in let ss:=answer (ys rs) u in
  run (serial n xs ys zs read) u=read rs ss (answer (zs rs ss) u).
Proof.
  intros rs ss. pose proof (proj1 (last rs ss)).
  unfold serial. rewrite plays by lia. fold rs. rewrite plays by lia. fold ss.
  rewrite plays by lia. apply PeakMachine.ignored.
Qed.

Lemma legal_serial : legal H (serial n xs ys zs read).
Proof.
  unfold serial.
  apply fits;[pose proof (proj1 (last [] []));lia|assumption|].
  intro rs. apply fits;[pose proof (proj1 (last rs []));lia|apply next|].
  intro ss. destruct (last rs ss) as [room ok].
  apply fits;[lia|assumption|intro ts;apply ignored].
Qed.
End Protocol.

Theorem three_lower h k D n H : Phases.three h k D n H ->
  RangeTotal.cost h k D<=n /\ SignalCap.cap h k D<=H.
Proof.
  intros (xs & ys & zs & read & first & next & last & ok).
  apply (proj1 (@JointBoth.optimal h k D n H)).
  exists (serial n xs ys zs read). split.
  - intros u wf dep. rewrite (@replay n H xs ys zs read last u). now apply ok.
  - now apply legal_serial.
Qed.

Theorem two_lower h k D n H : Phases.two h k D n H ->
  RangeTotal.cost h k D<=n /\ SignalCap.cap h k D<=H.
Proof. intro ok. exact (three_lower (Phases.embed ok)). Qed.

Theorem three_grow h k D n H n' H' : n<=n' -> H<=H' ->
  Phases.three h k D n H -> Phases.three h k D n' H'.
Proof.
  intros room height (xs & ys & zs & read & first & next & last & ok).
  exists xs,ys,zs,read. split;[exact (monotone height first)|].
  split;[intro rs;exact (monotone height (next rs))|]. split;[|assumption].
  intros rs ss. destruct (last rs ss) as [count safe]. split;[lia|exact (monotone height safe)].
Qed.

Theorem two_grow h k D n H n' H' : n<=n' -> H<=H' ->
  Phases.two h k D n H -> Phases.two h k D n' H'.
Proof.
  intros room height (xs & ys & read & first & next & ok).
  exists xs,ys,read. split;[exact (monotone height first)|]. split;[|assumption].
  intro rs. destruct (next rs) as [count safe]. split;[lia|exact (monotone height safe)].
Qed.

Print Assumptions plays.
Print Assumptions fits.
Print Assumptions replay.
Print Assumptions legal_serial.
Print Assumptions three_lower.
Print Assumptions two_lower.
Print Assumptions three_grow.
Print Assumptions two_grow.
