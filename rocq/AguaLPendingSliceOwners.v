(** Eliminate all four pi wrappers and the reserved empty list from
    the phase-A residual condition. The checking proof propagates
    pool geometry to every reachable statement, not just final heaps. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words AguaL AguaLAbiLayout AguaLArenaPool
  AguaLPendingDriver AguaLPendingLqPath AguaLPendingWorkerLoaded
  AguaLPendingScratchPool AguaLPendingSliceRows AguaLPendingSliceIntern
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceBypass
  AguaCheckerSourceProgram.
Import ListNotations X64Words AguaL AguaLAbiLayout AguaLArenaPool
  AguaLPendingDriver AguaLPendingLqPath AguaLPendingWorkerLoaded
  AguaLPendingScratchPool AguaLPendingSliceRows AguaLPendingSliceIntern
  AguaLPendingSliceTrace AguaLPendingSliceHandoff AguaLPendingSliceBypass.
Open Scope string_scope.
Unset Implicit Arguments.
Module AguaLPendingSliceOwners.
Local Notation P := AguaCheckerSourceProgram.
Local Opaque AguaCheckerSourceProgram W U abiFuelM invoke exec.
Definition handled owner :=
  String.eqb owner "pi_lit" || String.eqb owner "pi_lit_str" ||
  String.eqb owner "pi_ls" || String.eqb owner "pi_nstr" ||
  String.eqb owner "intern_reserved_pins".
Lemma entry owner fd k s :
  PoolSmall (heap s) -> lookup P owner = Some fd ->
  handled owner = true -> Safe k (body fd) s.
Proof.
  intros Small Lookup Cover. unfold handled in Cover.
  repeat rewrite orb_true_iff in Cover.
  destruct Cover as [[[[L|Str]|Uni]|N]|R].
  - apply String.eqb_eq in L. subst owner. rewrite piL in Lookup. injection Lookup as Eq.
    subst fd. exact (pair_safe "intern_lit" k s Small).
  - apply String.eqb_eq in Str. subst owner. rewrite piS in Lookup. injection Lookup as Eq.
    subst fd. exact (pair_safe "intern_lit_str" k s Small).
  - apply String.eqb_eq in Uni. subst owner. rewrite piU in Lookup. injection Lookup as Eq.
    subst fd. exact (pair_safe "intern_ls" k s Small).
  - apply String.eqb_eq in N. subst owner. rewrite piN in Lookup. injection Lookup as Eq.
    subst fd. exact (name_safe k s Small).
  - apply String.eqb_eq in R. subst owner. rewrite reserve in Lookup. injection Lookup as Eq.
    subst fd. exact (reserved_safe k s).
Qed.
Lemma reached fuel m owner k c s :
  PoolSmall m -> site fuel m owner k c s ->
  PoolSmall (heap s) /\ (handled owner = true -> Safe k c s).
Proof.
  intros Small Path. unfold site in Path.
  induction Path as
    [fd Lookup
    |owner k c d s Parent IH
    |owner k c d s mid Parent IH Prefix
    |owner k test c d s b Parent IH Test
    |owner k test c s Parent IH Test
    |owner k test c s mid Parent IH Test Prefix
    |owner k outputs name args s values fd Parent IH Args Lookup].
  - split; [exact Small|intros No;discriminate].
  - split; [exact (proj1 IH)|]. intro Cover. exact (proj1 (proj2 IH Cover)).
  - split; [exact (sizes k c s mid (proj1 IH) Prefix)|].
    intro Cover. exact (proj2 (proj2 IH Cover) mid Prefix).
  - split; [exact (proj1 IH)|]. intro Cover. destruct b.
    + exact (proj1 (proj2 IH Cover)).
    + exact (proj2 (proj2 IH Cover)).
  - split; [exact (proj1 IH)|]. intro Cover. exact (False_rect _ (proj2 IH Cover)).
  - split; [exact (sizes k c s mid (proj1 IH) Prefix)|].
    intro Cover. exact (False_rect _ (proj2 IH Cover)).
  - split; [exact (proj1 IH)|].
    exact (entry name fd k (State (heap s) (localsInit values)) (proj1 IH) Lookup).
Qed.

Lemma handled_low input pins owner k outputs f name writer prefix args s o n :
  Place f name writer prefix -> handled owner = true ->
  site abiFuelM (loaded input pins) owner (Datatypes.S k) (Call outputs name args) s ->
  evalArgs args s = Ok (List.app prefix [o;n]) ->
  poolTier o = W 0.
Proof.
  intros Site Cover Path Args.
  pose proof (proj2 (reached _ _ _ _ _ _ (AguaLPendingSliceBypass.initial input pins) Path)
    Cover) as At.
  destruct Site;exact (At _ Args).
Qed.

(** The 28 remaining owner names are the four [allowed] lists with
    [handled] removed. In particular this premise does not quantify
    over any pi_* use of the temporarily cleared scratch flag. *)
Definition Remaining input pins m :=
  forall owner k outputs f name writer prefix args s replies t i o n,
    Pick m f i o n ->
    Place f name writer prefix -> allowed owner name = true -> handled owner = false ->
    site abiFuelM (loaded input pins) owner (Datatypes.S k) (Call outputs name args) s ->
    evalArgs args s = Ok (List.app prefix [o;n]) ->
    invoke P (exec P k) name (List.app prefix [o;n]) s = Ok (replies,t) ->
    Inserted k f (heap s) writer prefix i o n ->
    LowOffset o n.
Theorem offsets input pins m : Remaining input pins m -> Offsets input pins m.
Proof.
  intros Other f i o n Row (owner & k & outputs & name & args & s & replies & t &
    writer & prefix & Where & Allowed & Path & Args & Run & New).
  destruct (handled owner) eqn:Covered.
  - left. exact (handled_low input pins owner k outputs f name writer prefix args s o n Where Covered Path Args).
  - exact (Other owner k outputs f name writer prefix args s replies t i o n
      Row Where Allowed Covered Path Args Run New).
Qed.
Theorem rows input pins m n :
  Handoff input pins m n -> Remaining input pins m -> LowRows m.
Proof.
  intros Hand Other.
  exact (AguaLPendingSliceHandoff.rows _ _ _ _ Hand (offsets _ _ _ Other)).
Qed.
Theorem ready input pins m n :
  Handoff input pins m n -> Remaining input pins m -> Ready m.
Proof.
  intros Hand Other.
  exact (AguaLPendingSliceHandoff.ready _ _ _ _ Hand (offsets _ _ _ Other)).
Qed.
End AguaLPendingSliceOwners.
Print Assumptions AguaLPendingSliceOwners.reached AguaLPendingSliceOwners.handled_low
  AguaLPendingSliceOwners.offsets AguaLPendingSliceOwners.rows AguaLPendingSliceOwners.ready.
