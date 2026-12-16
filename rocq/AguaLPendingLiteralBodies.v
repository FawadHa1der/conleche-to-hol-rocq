(** The active generated program has fourteen literal-interner callers.
    Only the modulus and gcd wrappers can re-use a nonempty input pair.
    The static policy checks all remaining bodies, including nested
    statements, against the same literal call. *)
From Stdlib Require Import Lists.List Strings.String Bool.Bool Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLPendingScratchPool AguaLPendingHighRows
  AguaLPendingLiteralWrappers
  AguaCheckerSourceProgram AguaLPendingPersistentCode AguaLPendingWorkerGraphCode
  AguaLPendingLiteralSpecial AguaCheckerSourcePart032 AguaCheckerSourcePart033
  AguaCheckerSourcePart034 AguaCheckerSourcePart035 AguaCheckerSourcePart045.
Import ListNotations X64Words AguaL AguaLPendingScratchPool AguaLPendingHighRows
  AguaLPendingLiteralWrappers.
Open Scope string_scope.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLPendingLiteralBodies.
Local Notation P := AguaCheckerSourceProgram.

Module W := AguaLPendingPersistentCode.
Module Graph := AguaLPendingWorkerGraphCode.
Definition caller f := existsb (String.eqb f)
  ["nat_add_lit";"nat_sub_lit";"nat_land_lit";"nat_lor_lit";"nat_xor_lit";
   "nat_mul_lit";"nat_shl_lit";"nat_shr_lit";"nat_div_lit";"nat_mod_lit";
   "nat_gcd_lit";"nat_pow_lit";"nat_pred_lit";"rom_lit"].
Definition policy (p:program) :=
  forallb (fun e => negb (W.active (fst e)) || caller (fst e) || plain (body (snd e))) p.
Lemma checked : policy P = true.
Proof. vm_compute. reflexivity. Qed.
Lemma closed p : policy p = true -> forall f fd,
  lookup p f = Some fd -> W.active f = true -> caller f = false -> plain (body fd) = true.
Proof.
  induction p as [|[key decl] rest IH]; intros Program f fd Lookup Allowed Outside; [discriminate|].
  cbn [policy forallb fst snd] in Program. apply andb_true_iff in Program as [Head Tail].
  cbn [lookup] in Lookup. destruct (String.eqb f key) eqn:E.
  - apply String.eqb_eq in E. subst f. injection Lookup as Same. subst fd.
    rewrite Allowed,Outside in Head. exact Head.
  - exact (IH Tail _ _ Lookup Allowed Outside).
Qed.

Lemma code1055 : lookup P "nat_add_lit" = Some AguaCheckerSourceFn1055.
Proof. reflexivity. Qed.
Lemma code1119 : lookup P "nat_sub_lit" = Some AguaCheckerSourceFn1119.
Proof. reflexivity. Qed.
Lemma code1081 : lookup P "nat_land_lit" = Some AguaCheckerSourceFn1081.
Proof. reflexivity. Qed.
Lemma code1086 : lookup P "nat_lor_lit" = Some AguaCheckerSourceFn1086.
Proof. reflexivity. Qed.
Lemma code1125 : lookup P "nat_xor_lit" = Some AguaCheckerSourceFn1125.
Proof. reflexivity. Qed.
Lemma code1090 : lookup P "nat_mul_lit" = Some AguaCheckerSourceFn1090.
Proof. reflexivity. Qed.
Lemma code1115 : lookup P "nat_shl_lit" = Some AguaCheckerSourceFn1115.
Proof. reflexivity. Qed.
Lemma code1117 : lookup P "nat_shr_lit" = Some AguaCheckerSourceFn1117.
Proof. reflexivity. Qed.
Lemma code1063 : lookup P "nat_div_lit" = Some AguaCheckerSourceFn1063.
Proof. reflexivity. Qed.
Lemma code1088 : lookup P "nat_mod_lit" = Some AguaCheckerSourceFn1088.
Proof. reflexivity. Qed.
Lemma code1078 : lookup P "nat_gcd_lit" = Some AguaCheckerSourceFn1078.
Proof. reflexivity. Qed.
Lemma code1111 : lookup P "nat_pow_lit" = Some AguaCheckerSourceFn1111.
Proof. reflexivity. Qed.
Lemma code1113 : lookup P "nat_pred_lit" = Some AguaCheckerSourceFn1113.
Proof. reflexivity. Qed.
Lemma code1454 : lookup P "rom_lit" = Some AguaCheckerSourceFn1454.
Proof. reflexivity. Qed.

Local Opaque AguaCheckerSourceProgram.
Definition Reused f s :=
  (f = "nat_mod_lit" -> locals s 3 = W 0 ->
    Inside (heap s) (locals s 0) (locals s 1)) /\
  (f = "nat_gcd_lit" ->
    G.Pick (heap s) (locals s 0) (locals s 1) (locals s 2) (locals s 3)).
Lemma visible f : caller f = true -> C.stop f && negb (Graph.pool f) = false.
Proof.
  intro Yes. unfold caller in Yes. apply existsb_exists in Yes as [name [Names Eq]].
  apply String.eqb_eq in Eq. subst f. destruct Names as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]]]]]];
    subst name;reflexivity.
Qed.
Theorem scoped f fd k s :
  caller f = true -> lookup P f = Some fd -> C.Hot (heap s) -> Reused f s ->
  Scoped k (body fd) s.
Proof.
  intros Yes Lookup Hot Inputs. unfold caller in Yes. apply existsb_exists in Yes as [name [Names Eq]].
  apply String.eqb_eq in Eq. subst f. destruct Names as [E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[E|[]]]]]]]]]]]]]]];
    subst name.
  - rewrite code1055 in Lookup. injection Lookup as Same. subst fd.
    exact (simple k "nat_add" s eq_refl Hot).
  - rewrite code1119 in Lookup. injection Lookup as Same. subst fd.
    exact (simple k "nat_sub" s eq_refl Hot).
  - rewrite code1081 in Lookup. injection Lookup as Same. subst fd.
    exact (simple k "nat_land" s eq_refl Hot).
  - rewrite code1086 in Lookup. injection Lookup as Same. subst fd.
    exact (simple k "nat_lor" s eq_refl Hot).
  - rewrite code1125 in Lookup. injection Lookup as Same. subst fd.
    exact (simple k "nat_xor" s eq_refl Hot).
  - rewrite code1090 in Lookup. injection Lookup as Same. subst fd.
    exact (simple k "nat_mul" s eq_refl Hot).
  - rewrite code1115 in Lookup. injection Lookup as Same. subst fd.
    exact (simple k "nat_shl" s eq_refl Hot).
  - rewrite code1117 in Lookup. injection Lookup as Same. subst fd.
    exact (simple k "nat_shr" s eq_refl Hot).
  - rewrite code1063 in Lookup. injection Lookup as Same. subst fd.
    exact (quotient k s Hot).
  - rewrite code1088 in Lookup. injection Lookup as Same. subst fd.
    exact (remainder k s Hot (proj1 Inputs eq_refl)).
  - rewrite code1078 in Lookup. injection Lookup as Same. subst fd.
    exact (gcd k s Hot (proj2 Inputs eq_refl)).
  - rewrite code1111 in Lookup. injection Lookup as Same. subst fd.
    exact (AguaLPendingLiteralSpecial.power_input k s Hot).
  - rewrite code1113 in Lookup. injection Lookup as Same. subst fd.
    exact (AguaLPendingLiteralSpecial.predecessor k s Hot).
  - rewrite code1454 in Lookup. injection Lookup as Same. subst fd.
    exact (AguaLPendingLiteralSpecial.rom k s Hot).
Qed.
End AguaLPendingLiteralBodies.
