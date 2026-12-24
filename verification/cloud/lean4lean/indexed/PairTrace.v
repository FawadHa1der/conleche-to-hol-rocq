(** The penultimate turn. One unit below the uniform hiding
    threshold only the last bit following a right turn can be lost. *)
From Stdlib Require Import List Arith Bool Lia.
From LeanPort Require Import Syntax Universes Checker Declarations Inductive
  SemanticModel DeclarativeTyping TypingLemmas EnvDeclTheory.
From Joint Require Import Singleton ExecutableIota CallReader ArrowMachine
  PrefixMatchBridge PrefixMatchStream LimitDecl LimitGate TwinStep BodyChecks
  NestedCore IotaRun SwitchKey DecisionChurch SyncTyping SyncSample SyncChoice.
Import ListNotations.
Set Implicit Arguments.
Unset Strict Implicit.
From Joint Require CrossBase ArrowReader DecisionCost.
From Joint Require Import SyncFilter SyncDetect ShapeBase.

From Joint Require ShapeSub ShapeLevel ShapeCompare ShapeFrontSort ShapeFrontExpect ShapeDecl.
From Joint Require ShapeTarget ShapePre.
From Joint Require Import ShapeAlphaBase ShapeInfer.
From Joint Require ShapeRaw ShapeSubmit.
From Joint Require Import PrefixMatchRead PrefixMatch PrefixMatchAlias PureMoreTrace
  MotiveDeclHistory ShapeHistory ShapeSubmit ShapePublic.
From Joint Require ShapeDeclExact ShapeRun ShapeAlphaRange.
From Joint Require ShapeCross ShapeDeclApart ShapeBridge ShapeHistoryApart GateAdmit.
From Joint Require Import ShapeMixed ShapeHistoryApart.
From Joint Require ShapeHistoryWords ShapeAlphaTwins.
From Joint Require Import ShapeMixAdmit ShapeHistoryWords.
From Joint Require Import ShapeAuditPath.

From Joint Require Import ShapeAudit.
From Joint Require Import ShapePad.
From Joint Require Import ShapePadBound.
From Joint Require ShapeTwo.

From Joint Require ShapePadGame.

Fixpoint key (k:nat) (w:list bool) : list bool :=
  match k,w with
  | 0,true::_ => [true;false]
  | S j,b::v => b::key j v
  | _,_ => w
  end.

Lemma suffix k z a b : length z = k ->
  key k (z++[a;b]) = z++[a;if a then false else b].
Proof.
  intros <-. induction z;[destruct a;reflexivity|cbn [app key length];congruence].
Qed.

Lemma split_word k (w:list bool) : length w = k+2 ->
  exists z a b, length z=k /\ w=z++[a;b].
Proof.
  revert w. induction k as [|k ih].
  - intros [|a [|b [|c w]]] len;try discriminate. exists [],a,b;auto.
  - intros [|c w] len;[discriminate|]. cbn [length] in len.
    destruct (ih w ltac:(lia)) as [z [a [b [size ->]]]].
    exists (c::z),a,b. cbn [app length]. auto.
Qed.

Lemma first p b w : bit_of (inside p (b::w)) = b.
Proof. destruct b;[reflexivity|]. destruct w as [|[] w];[destruct p| |];reflexivity. Qed.

Lemma decode_step p w b u d : 1 <= length w ->
  7+length w < cmp p (b::w) u d ->
  bit_of u = b /\ (b=true /\ length w=1 \/
     inside p w = next u \/ 6+length w < cmp p w (next u) d).
Proof.
  intros nonempty. pose proof (short p w) as bound.
  unfold cmp,inside in *. destruct u as [|[|x y] r];destruct b;
    cbn [app turns ShapeCross.fee ShapeCross.same bit_of next];try lia.
  - cbn [right_depth]. lia.
  - destruct (Bool.eqb true d);intros high;split;try reflexivity.
    all: destruct (Nat.eq_dec (length w) 1) as [eq|neq];[left;auto|right;right;lia].
  - pose proof (tight p w d) as hi. unfold cmp,inside in hi.
    destruct (ShapeCross.same (turns (w ++ repeat false p)) leaf true d) eqn:e;[|lia].
    apply ShapeCross.agreement in e as [bad _].
    destruct w as [|[] w];[destruct p| |];discriminate.
  - intros hi. split;[reflexivity|right].
    destruct (ShapeCross.same (turns (w ++ repeat false p)) (fork x y) true d) eqn:e.
    + left. apply ShapeCross.agreement in e. tauto.
    + right. lia.
Qed.

Lemma recover_inside p w : recover (length w) (inside p w) = w.
Proof. exact (decode_hide p w). Qed.

Lemma final_bit p b u d : 7 < cmp p [b] u d -> bit_of u = b.
Proof.
  unfold cmp,inside. destruct b,u as [|[|x y] r];
    cbn [app turns ShapeCross.fee ShapeCross.same bit_of];auto;try lia.
  all: destruct p;cbn [repeat turns right_depth ShapeCross.same ShapeCross.fee];lia.
Qed.

Lemma inner_key p k w u d : length w=k+2 ->
  k+8 < cmp p w u d -> key k (recover (k+2) u) = key k w.
Proof.
  revert w u. induction k as [|k ih];intros [|b w] u len high;try discriminate;
    cbn [length] in len.
  - destruct w as [|a [|c w]];try discriminate.
    destruct (@decode_step p [a] b u d (le_n 1) high) as [bit rest].
    cbn [recover Nat.add]. rewrite bit. destruct b;[reflexivity|].
    destruct rest as [[bad _]|[eq|more]];[discriminate| |].
    + rewrite <-eq,first. reflexivity.
    + rewrite (@final_bit p a (next u) d more). reflexivity.
  - destruct (@decode_step p w b u d ltac:(lia) ltac:(lia)) as [bit rest].
    change (bit_of u :: key k (recover (k+2) (next u)) = b :: key k w).
    rewrite bit. f_equal. destruct rest as [[_ bad]|[eq|more]];[lia| |].
    + assert (sz : k+2=length w) by lia. rewrite <-eq,sz,recover_inside. reflexivity.
    + apply ih;lia.
Qed.

Theorem locate p k w u d : length w=k+2 ->
  k+10 < ShapeCross.fee (hide p w) u 0 true d ->
  key k (guess (k+2) u) = key k w.
Proof.
  intros len high. unfold guess. apply (@inner_key p k w _ d len).
  unfold hide,code in high. unfold cmp,inside.
  destruct u as [|a [|r s]];cbn [inner ShapeCross.fee right_depth] in *;[lia| |].
  - destruct a;cbn [ShapeCross.fee ShapeCross.same] in high;
      destruct (Bool.eqb true d);lia.
  - pose proof (small a d) as a0. pose proof (small s d) as s0.
    cbn [ShapeCross.fee] in a0,s0.
    destruct (ShapeCross.same leaf a true d),
      (ShapeCross.same (turns (w ++ repeat false p)) r true d);lia.
Qed.

Print Assumptions suffix.
Print Assumptions split_word.
Print Assumptions first.
Print Assumptions decode_step.
Print Assumptions recover_inside.
Print Assumptions final_bit.
Print Assumptions inner_key.
Print Assumptions locate.
