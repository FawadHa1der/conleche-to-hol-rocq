(** Connect all nine binary families to actual check_a prefixes.
    The shift cases use the arity check on the originating call.
    All other cases need only the body and the publication prefix. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLAbiLayout AguaLInlineBody
  AguaLPendingPoolSites AguaLPendingLqPath AguaLPendingSliceTrace
  AguaLPendingSliceHandoff AguaLPendingSliceWrites AguaLPendingSliceResidue
  AguaLPendingSliceSingle AguaLPendingSliceCopies AguaLPendingSliceBounds
  AguaLPendingSliceCapacity AguaLPendingSliceGuards AguaLPendingSliceAdd
  AguaLPendingSliceDiv AguaLPendingSliceShift AguaLPendingSliceStores
  AguaLPendingDriver AguaLPendingScratchPool AguaCheckerSourceProgram.
Import ListNotations X64Words X64CompilerBin AguaL AguaLAbiLayout
  AguaLPendingLqPath AguaLPendingSliceTrace AguaLPendingSliceHandoff
  AguaLPendingSliceWrites AguaLPendingSliceResidue AguaLPendingSliceSingle
  AguaLPendingSliceCopies AguaLPendingSliceBounds AguaLPendingSliceGuards
  AguaLPendingDriver AguaLPendingScratchPool.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceBinary.
Local Notation P := AguaCheckerSourceProgram.
Local Notation binary := (AguaLPendingPoolSites.binary).
Definition handled f := single f || copies f || binary f.
Fixpoint sized c :=
  match c with
  | Seq a b | Ite _ a b => sized a && sized b
  | While _ a => sized a
  | Call _ name args => negb (binary name) || Nat.eqb (List.length args) 4
  | _ => true
  end.
Definition checked (p : program) := forallb (fun d => sized (body (snd d))) p.
Lemma check : checked P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma found p : checked p = true -> forall name fd,
  lookup p name = Some fd -> sized (body fd) = true.
Proof.
  induction p as [|[f code] rest IH];intros Check name fd Find;[discriminate|].
  cbn [checked forallb snd] in Check. apply andb_true_iff in Check as [Head Tail].
  cbn [lookup] in Find. destruct (String.eqb name f) eqn:Eqn.
  - injection Find as Eq. subst fd. exact Head.
  - exact (IH Tail _ _ Find).
Qed.
Local Opaque AguaCheckerSourceProgram W U abiFuelM exec invoke.
Lemma entry name fd k args values s :
  handled name = true -> sized (Call [] name args) = true ->
  evalArgs args s = Ok values -> lookup P name = Some fd ->
  Safe k (body fd) (State (heap s) (localsInit values)).
Proof.
  unfold handled. intros Pick Arity Args Find.
  apply orb_true_iff in Pick as [Other|Math].
  - apply orb_true_iff in Other as [One|Many].
    + exact (AguaLPendingSliceStores.one _ _ _ _ One Find).
    + exact (AguaLPendingSliceStores.many _ _ _ _ Many Find).
  - cbn [sized] in Arity. rewrite Math in Arity. cbn [negb orb] in Arity.
    rewrite <- (@AguaLInlineBody.eval_args_length args s values Args) in Arity.
    destruct values as [|a [|b [|c [|d [|e es]]]]]; try discriminate Arity.
    unfold AguaLPendingPoolSites.binary in Math.
    apply existsb_exists in Math as [f [Name Eq]]. apply String.eqb_eq in Eq. subst name.
    cbn [List.In] in Name. repeat destruct Name as [<-|Name]; try contradiction.
    + exact (AguaLPendingSliceAdd.binary _ _ _ _ _ AguaLPendingSliceAdd.addition Find).
    + exact (AguaLPendingSliceAdd.binary _ _ _ _ _ AguaLPendingSliceAdd.subtraction Find).
    + exact (AguaLPendingSliceDiv.divmod _ _ _ Find).
    + exact (AguaLPendingSliceAdd.binary _ _ _ _ _ AguaLPendingSliceAdd.conjunction Find).
    + exact (AguaLPendingSliceAdd.binary _ _ _ _ _ AguaLPendingSliceAdd.disjunction Find).
    + exact (AguaLPendingSliceAdd.multiply _ _ _ Find).
    + exact (AguaLPendingSliceShift.shl _ _ _ _ _ _ _ Find).
    + exact (AguaLPendingSliceShift.shr _ _ _ _ _ _ _ Find).
    + exact (AguaLPendingSliceAdd.binary _ _ _ _ _ AguaLPendingSliceAdd.exclusive Find).
Qed.
Lemma reached fuel initial owner k c s :
  site fuel initial owner k c s -> sized c = true /\ (handled owner = true -> Safe k c s).
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - split;[exact (found _ check _ _ Lookup)|discriminate].
  - destruct IH as [Both Good]. cbn [sized] in Both. apply andb_true_iff in Both as [A B].
    split; [exact A|intro Pick;exact (proj1 (Good Pick))].
  - destruct IH as [Both Good]. cbn [sized] in Both. apply andb_true_iff in Both as [A B].
    split; [exact B|intro Pick;exact (proj2 (Good Pick) mid Prefix)].
  - destruct IH as [Both Good]. cbn [sized] in Both. apply andb_true_iff in Both as [A B].
    destruct b.
    + split;[exact A|intro Pick;exact (proj1 (Good Pick))].
    + split;[exact B|intro Pick;exact (proj2 (Good Pick))].
  - split; [exact (proj1 IH)|intro Pick;exact (silent _ _ _ (proj2 IH Pick))].
  - exact IH.
  - split;[exact (found _ check _ _ Lookup)|].
    intro Pick. exact (entry _ _ k args values s Pick (proj1 IH) Args Lookup).
Qed.
Definition remaining name := existsb (String.eqb name)
  ["ls_put";"nat_dec";"pls_arm";"pre_ls_put";"pre_nat_dec";"pre_str_put_esc";"str_put_esc"].
Lemma classify name : writer name = true -> handled name = false -> remaining name = true.
Proof.
  unfold writer. intros Pick No.
  apply existsb_exists in Pick as [f [Name Eq]]. apply String.eqb_eq in Eq. subst name.
  cbn [List.In] in Name. repeat destruct Name as [<-|Name]; try contradiction;
    first [reflexivity | discriminate No].
Qed.
Definition Remaining input pins :=
  forall owner k b d s x y,
    remaining owner = true ->
    site abiFuelM (loaded input pins) owner (Datatypes.S k) (St64 1 (Const (W 0)) (Binary BAdd b d)) s ->
    evalE b s = Ok x -> evalE d s = Ok y ->
    Capacity (heap s) -> Reserved (heap s) x y.
Theorem strong input pins : Remaining input pins -> AguaLPendingSliceCapacity.Strong input pins.
Proof.
  intros Rest owner k b d s x y Allowed Path Base Count.
  destruct (handled owner) eqn:Pick.
  - exact (proj2 (reached _ _ _ _ _ _ Path) Pick b d x y eq_refl Base Count).
  - exact (Rest _ _ _ _ _ _ _ (classify _ Allowed Pick) Path Base Count).
Qed.
Theorem room input pins : Remaining input pins -> AguaLPendingSliceWrites.Room input pins.
Proof.
  intro Rest. exact (AguaLPendingSliceCapacity.room _ _ (strong _ _ Rest)).
Qed.
Theorem ready input pins m n :
  Handoff input pins m n -> Remaining input pins -> Arithmetic input pins -> Ready m.
Proof.
  intros Hand Other Math.
  exact (AguaLPendingSliceResidue.ready _ _ _ _ Hand
    (targets _ _ (room input pins Other)) Math).
Qed.
End AguaLPendingSliceBinary.
Print Assumptions AguaLPendingSliceGuards.closed AguaLPendingSliceGuards.fits
  AguaLPendingSliceGuards.transfer AguaLPendingSliceAdd.binary AguaLPendingSliceAdd.multiply
  AguaLPendingSliceDiv.divmod AguaLPendingSliceShift.shl AguaLPendingSliceShift.shr
  AguaLPendingSliceStores.one AguaLPendingSliceStores.many AguaLPendingSliceBinary.check
  AguaLPendingSliceBinary.entry AguaLPendingSliceBinary.reached AguaLPendingSliceBinary.classify
  AguaLPendingSliceBinary.strong AguaLPendingSliceBinary.room AguaLPendingSliceBinary.ready.
