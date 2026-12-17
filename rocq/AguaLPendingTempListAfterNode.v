(** Both node_const wrappers feed the returned offset and length
    directly to intern_ls. Specializing the generic parser proof here
    also fixes the single input argument and hence the initial count. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPool AguaLArenaWriteRecord AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingPinReadLevel
  AguaLPendingTempListAfterReachColumn AguaLPendingTempListAfterParseLoop AguaLPendingTempListFresh
  AguaLPendingTempListAfterListStores AguaLPendingTempListAfterRomCopy
  AguaLPendingTempHandles AguaLPendingTempListAfterCells
  AguaCheckerSourceProgram AguaCheckerSourcePart037 AguaCheckerSourcePart055.
Import ListNotations X64Words AguaL AguaLStage AguaLBceLoads AguaLBceState
  AguaLArenaMemory AguaLArenaPool AguaLArenaWriteRecord AguaLPendingLqPath
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingTempListFresh
  AguaLPendingTempHandles.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingTempListAfterNode.
Local Notation P := AguaCheckerSourceProgram.
Local Notation Inside := AguaLPendingTempListAfterCells.Inside.

Definition node owner := owner = "node_const" \/ owner = "pre_node_const".
Lemma live : lookup P "node_const" = Some AguaCheckerSourceFn1212.
Proof. reflexivity. Qed.
Lemma rom : lookup P "pre_node_const" = Some AguaCheckerSourceFn1777.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U invoke exec.
Section Root.
Variables input pins : list X64Words.byte.
Variable fuel : nat.
Local Notation At := (site fuel (loaded input pins)).
Fixpoint quiet c := match c with
  | Seq a b | Ite _ a b => quiet a && quiet b
  | While _ a => quiet a
  | Call _ f _ => negb (String.eqb f "intern_ls")
  | _ => true
  end.
Fixpoint Scope owner (k:nat) c s {struct c} : Prop := match c with
  | Seq a b => Scope owner k a s /\ forall t, step P (exec P k) a s = Ok (Normal,t) ->
      At owner (Datatypes.S k) a s -> Scope owner k b t
  | Ite _ a b => Scope owner k a s /\ Scope owner k b s
  | While _ a => quiet a = true
  | Call _ f es => f = "intern_ls" -> forall o n,
      evalArgs es s = Ok [o;n] -> Inside o n -> Payload (heap s) o n
  | _ => True
  end.
Lemma plain owner k c s : quiet c = true -> Scope owner k c s.
Proof.
  revert k s. induction c as
    [|x e|a j e|a j e|a IHa b IHb|test a IHa b IHb|test a IHa|
     |es|xs f args|e|g e|a tier j e|dest di src si n|dest di src si n|
     x src j e classes|a tier j e]; intros k s Safe; cbn [quiet] in Safe;cbn [Scope];try exact I.
  - apply andb_true_iff in Safe as [A B]. split;[exact (IHa _ _ A)|intros;apply IHb;exact B].
  - apply andb_true_iff in Safe as [A B]. exact (conj (IHa _ _ A) (IHb _ _ B)).
  - exact Safe.
  - intro Eq. subst f. discriminate Safe.
Qed.

Lemma build owner k f tail s : AguaLPendingTempListAfterListStores.parser f ->
  (forall t, Scope owner k tail t) ->
  Scope owner k (Seq (Call [2%nat] "name_get" [Var 0])
    (Seq (Call [3%nat;4%nat] f [Var 1])
    (Seq (Call [5%nat] "intern_ls" [Var 3;Var 4]) tail))) s.
Proof.
  intros Parser Rest. split;[apply plain;reflexivity|]. intros start _ _.
  split;[destruct Parser as [->| ->];apply plain;reflexivity|]. intros mid Run Path.
  destruct (AguaLPendingPinReadLevel.called _ _ _ _ _ _ Run)
    as (args & replies & after & Args & Call & End).
  cbn [evalArgs evalE bind] in Args. injection Args as Eq. subst args mid.
  pose proof (AguaLPendingTempListAfterReachColumn.shape _ _ _ _ _ _ Path) as Tree.
  change (negb (AguaLPendingTempListAfterReachColumn.special owner) = true) in Tree.
  apply negb_true_iff in Tree.
  pose proof (AguaLPendingTempListAfterReachColumn.loaded_column _ _ _ _ _ _ _ Path Tree) as Good.
  destruct (AguaLPendingTempListAfterParseLoop.parse _ _ _ _ _ _ Parser Good Call)
    as (base & count & Reply & Width). subst replies.
  split;[|intros;apply Rest]. intros _ o n Eval Room.
  cbn [evalArgs evalE bind setLocs setLoc locals Nat.eqb hd tl] in Eval.
  injection Eval as Offset Length. subst o n.
  exact (AguaLPendingTempListAfterRomCopy.filled _ _ _ Room Width).
Qed.
Lemma reached owner n c s : At owner n c s ->
  node owner -> match n with O => True | Datatypes.S k => Scope owner k c s end.
Proof.
  intro Path. induction Path as
    [fd Lookup|owner k a b s Path IH|owner k a b s mid Path IH Prefix
    |owner k test a b s value Path IH Guard|owner k test a s Path IH Guard
    |owner k test a s mid Path IH Guard Body
    |owner k outputs f args s values fd Path IH Args Lookup]; intro Which.
  - destruct Which as [Bad|Bad];discriminate Bad.
  - exact (proj1 (IH Which)).
  - exact (proj2 (IH Which) mid Prefix (@First _ _ _ _ _ _ _ _ _ Path)).
  - destruct value;[exact (proj1 (IH Which))|exact (proj2 (IH Which))].
  - exact (plain _ _ _ _ (IH Which)).
  - destruct k;[exact I|exact (IH Which)].
  - destruct k;[exact I|]. destruct Which as [Live|Rom].
    + subst f. rewrite live in Lookup. injection Lookup as Eq. subst fd.
      cbn [body AguaCheckerSourceFn1212]. apply build;[left;reflexivity|intro t;apply plain;reflexivity].
    + subst f. rewrite rom in Lookup. injection Lookup as Eq. subst fd.
      cbn [body AguaCheckerSourceFn1777]. apply build;[right;reflexivity|intro t;apply plain;reflexivity].
Qed.
Theorem payload owner k outputs args s o n :
  node owner -> At owner (Datatypes.S k) (Call outputs "intern_ls" args) s ->
  evalArgs args s = Ok [o;n] -> Inside o n -> Payload (heap s) o n.
Proof. intros Which Path. exact (reached _ _ _ _ Path Which eq_refl o n). Qed.
End Root.
End AguaLPendingTempListAfterNode.
Print Assumptions AguaLPendingTempListAfterNode.build
  AguaLPendingTempListAfterNode.payload.
