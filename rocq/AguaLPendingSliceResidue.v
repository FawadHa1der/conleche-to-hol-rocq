(** Only arithmetic remainders remain. Both the modulus and GCD wrappers
    feed the corresponding arithmetic results directly to intern_lit.
    The two residual conditions refer to the actual nested arithmetic
    calls, with their actual four evaluated operands and return tuples. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLBceLoads
  AguaLFrontIdGet AguaLPendingDriver AguaLPendingScratchPool
  AguaLPendingLqPath AguaLPendingSliceRows AguaLPendingSliceTrace
  AguaLPendingSliceOwners AguaLPendingSliceCursor AguaLPendingSliceHandoff
  AguaLPendingSliceApply AguaCheckerSourceProgram AguaCheckerSourcePart033
  AguaCheckerSourcePart034.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLBceLoads
  AguaLFrontIdGet AguaLPendingDriver AguaLPendingScratchPool
  AguaLPendingLqPath AguaLPendingSliceRows AguaLPendingSliceTrace
  AguaLPendingSliceOwners AguaLPendingSliceCursor AguaLPendingSliceHandoff
  AguaLPendingSliceApply.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceResidue.
Local Notation P := AguaCheckerSourceProgram.
Definition shape owner name (out : list nat) (j : nat) :=
  (owner = "nat_mod_lit" /\ name = "nat_divmod" /\ out = [4%nat;5%nat;6%nat;7%nat] /\ j = 2%nat) \/
  (owner = "nat_gcd_lit" /\ name = "nat_gcd" /\ out = [4%nat;5%nat] /\ j = 0%nat).
Definition operands := [Var 0;Var 1;Var 2;Var 3].
Definition Arithmetic input pins :=
  forall owner name out j k s vs t,
    shape owner name out j ->
    site abiFuelM (loaded input pins) owner (Datatypes.S k) (Call out name operands) s ->
    invoke P (exec P k) name [locals s 0;locals s 1;locals s 2;locals s 3] s = Ok (vs,t) ->
    Flag (heap t) = W 0 ->
    LowOffset (hd (W 0) (skipn j vs)) (hd (W 0) (tl (skipn j vs))).
Lemma residue owner f name writer prefix :
  Place f name writer prefix -> allowed owner name = true ->
  handled owner = false -> accounted owner = false ->
  name = "intern_lit" /\ prefix = [] /\ (owner = "nat_mod_lit" \/ owner = "nat_gcd_lit").
Proof.
  intros Where Pick Old New.
  unfold allowed in Pick. apply existsb_exists in Pick as [n [Occurs Eq]].
  apply String.eqb_eq in Eq. subst owner.
  destruct Where; simpl in Occurs;
    repeat destruct Occurs as [<-|Occurs]; try contradiction;
    first [discriminate Old|discriminate New|split;[reflexivity|split;[reflexivity|first [left;reflexivity|right;reflexivity]]]].
Qed.
Lemma mod_code : lookup P "nat_mod_lit" = Some AguaCheckerSourceFn1088.
Proof. reflexivity. Qed.
Lemma gcd_code : lookup P "nat_gcd_lit" = Some AguaCheckerSourceFn1078.
Proof. reflexivity. Qed.
Local Opaque AguaCheckerSourceProgram W U abiFuelM exec invoke.
Section Path.
Variables input pins : list X64Words.byte.
Variable Math : Arithmetic input pins.
Local Notation At := (site abiFuelM (loaded input pins)).
Fixpoint Into owner k c s {struct c} : Prop :=
  match c with
  | Seq a b => Into owner k a s /\ forall t,
      forall p, k = Datatypes.S p -> At owner k a s -> step P (exec P p) a s = Ok (Normal,t) ->
      Into owner k b t
  | Ite _ _ _ | While _ _ => False
  | Call _ name args => name = "intern_lit" -> forall o n,
      evalArgs args s = Ok [o;n] -> Flag (heap s) = W 0 -> LowOffset o n
  | _ => True
  end.
Lemma enter owner fd k s :
  lookup P owner = Some fd -> (owner = "nat_mod_lit" \/ owner = "nat_gcd_lit") ->
  Into owner k (body fd) s.
Proof.
  intros Find [Picked|Picked]; subst owner.
  - rewrite mod_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1088].
    split; [intro Bad;discriminate|]. intros t p -> Path Run.
    split; [|intros;exact I]. intros _ o n Args Off.
    cbn [step evalArgs evalE bind] in Run.
    destruct (invoke P (exec P p) "nat_divmod"
      [locals s 0;locals s 1;locals s 2;locals s 3] s) as [[vs u]|err] eqn:CallAt;
      cbn [bind] in Run; [|discriminate].
    injection Run as Last. subst t. cbn [evalArgs evalE bind] in Args.
    injection Args as OEq NEq. subst o n.
    pose proof (Math "nat_mod_lit" "nat_divmod" [4%nat;5%nat;6%nat;7%nat] 2%nat p s vs u
      (or_introl (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))) Path CallAt Off) as Low.
    destruct vs as [|a [|b vs]];exact Low.
  - rewrite gcd_code in Find. injection Find as Eq. subst fd.
    cbn [body AguaCheckerSourceFn1078].
    split; [intro Bad;discriminate|]. intros t p -> Path Run.
    split; [|intros;exact I]. intros _ o n Args Off.
    cbn [step evalArgs evalE bind] in Run.
    destruct (invoke P (exec P p) "nat_gcd"
      [locals s 0;locals s 1;locals s 2;locals s 3] s) as [[vs u]|err] eqn:CallAt;
      cbn [bind] in Run; [|discriminate].
    injection Run as Last. subst t. cbn [evalArgs evalE bind] in Args.
    injection Args as OEq NEq. subst o n.
    exact (Math "nat_gcd_lit" "nat_gcd" [4%nat;5%nat] 0%nat p s vs u
      (or_intror (conj eq_refl (conj eq_refl (conj eq_refl eq_refl)))) Path CallAt Off).
Qed.
Lemma reaches owner k c s :
  At owner k c s -> (owner = "nat_mod_lit" \/ owner = "nat_gcd_lit") -> Into owner k c s.
Proof.
  intro Path. unfold site in Path. induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup]; intro Pick.
  - destruct Pick;discriminate.
  - exact (proj1 (IH Pick)).
  - exact (proj2 (IH Pick) mid k eq_refl (@First _ _ _ _ _ _ _ _ _ Parent) Prefix).
  - exact (False_rect _ (IH Pick)).
  - exact (False_rect _ (IH Pick)).
  - exact (False_rect _ (IH Pick)).
  - exact (enter _ _ _ _ Lookup Pick).
Qed.
Theorem remaining m : Rest input pins m accounted.
Proof.
  intros owner k outputs f name writer prefix args s replies t i o n
    Row PlaceAt Allowed Open NotSelected Path Args Run New.
  destruct (residue _ _ _ _ _ PlaceAt Allowed Open NotSelected) as (-> & -> & Pick).
  exact (reaches _ _ _ _ Path Pick eq_refl o n Args
    (front_id_ld64 _ _ _ _ (proj1 (proj2 (proj2 New))))).
Qed.
End Path.
Theorem ready input pins m n :
  Handoff input pins m n -> AtEntries input pins entries -> Arithmetic input pins -> Ready m.
Proof.
  intros Hand Entries Math.
  exact (AguaLPendingSliceApply.ready _ _ _ _ Hand Entries (remaining _ _ Math m)).
Qed.
End AguaLPendingSliceResidue.
Print Assumptions AguaLPendingSliceResidue.residue AguaLPendingSliceResidue.reaches
  AguaLPendingSliceResidue.remaining AguaLPendingSliceResidue.ready.
