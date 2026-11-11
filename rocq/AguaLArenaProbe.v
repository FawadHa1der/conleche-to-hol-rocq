(** The exact finite word-level cons-table probe from ConsLibSpecBase.
    Its recursive budget is n-d, with the word counter's no-wrap proof. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLArenaMemory AguaLArenaSlots.
Import ListNotations X64Words AguaL AguaLArenaMemory AguaLArenaSlots.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLArenaProbe.
Definition probeValue sl b r j := slotDecode (getD (W 0) sl (U (add r (mul j (W 2))))) b.
Definition probeKey sl r j := getD (W 0) sl (U (add (add r (mul j (W 2))) (W 1))).
Definition probeMatch sl mt ex q b r j := eqb (probeKey sl r j) q && (ex || mt (sub (probeValue sl b r j) (W 1))).
Fixpoint probeFuel fuel sl mt ex q b n r j d := match fuel with
| O=>[]
| Datatypes.S k=>if U d<?U n then
    if eqb (probeValue sl b r j) (W 0) then [W 0;W 0;j;d]
    else if probeMatch sl mt ex q b r j then [W 1;sub (probeValue sl b r j) (W 1);j;d]
    else probeFuel k sl mt ex q b n r (probeNext n j) (add d (W 1))
  else []
end.
Definition probe sl mt ex q b n r j d := probeFuel (Z.to_nat (U n-U d)) sl mt ex q b n r j d.
Local Opaque U W add mul sub eqb getD.
Lemma probe_counter_next n d : U d<U n -> U (add d (W 1))=U d+1.
Proof. intro Less; rewrite add_unsigned,one_unsigned,Z.mod_small; [reflexivity|pose proof (U_range d); pose proof (U_range n); lia]. Qed.
Lemma probe_budget_next n d : U d<U n ->
  Z.to_nat (U n-U d)=Datatypes.S (Z.to_nat (U n-U (add d (W 1)))).
Proof. intro Less; rewrite (probe_counter_next n d Less); rewrite <-Z2Nat.inj_succ by lia; f_equal; lia. Qed.
Theorem probe_equation sl mt ex q b n r j d : probe sl mt ex q b n r j d=
  if U d<?U n then
    if eqb (probeValue sl b r j) (W 0) then [W 0;W 0;j;d]
    else if probeMatch sl mt ex q b r j then [W 1;sub (probeValue sl b r j) (W 1);j;d]
    else probe sl mt ex q b n r (probeNext n j) (add d (W 1))
  else [].
Proof.
  unfold probe; destruct (U d<?U n) eqn:Less.
  - rewrite probe_budget_next by (apply Z.ltb_lt; exact Less); cbn [probeFuel]; rewrite Less; reflexivity.
  - apply Z.ltb_ge in Less; replace (Z.to_nat (U n-U d)) with 0%nat by lia; reflexivity.
Qed.
Theorem probe_free sl mt ex q b n r j d : U d<U n -> probeValue sl b r j=W 0 ->
  probe sl mt ex q b n r j d=[W 0;W 0;j;d].
Proof. intros Less Free; rewrite probe_equation,(proj2 (Z.ltb_lt _ _) Less),Free,X64Words.eqb_refl; reflexivity. Qed.
Theorem probe_full sl mt ex q b n r j d : U n<=U d -> probe sl mt ex q b n r j d=[].
Proof. intro Full; rewrite probe_equation,(proj2 (Z.ltb_ge _ _) Full); reflexivity. Qed.
Print Assumptions probe_equation.
End AguaLArenaProbe.
