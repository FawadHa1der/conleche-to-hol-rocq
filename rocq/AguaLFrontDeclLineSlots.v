(** The original nine-value declaration call installs all eight enclosing
    line payload slots, together with its exact next cursor. *)
From Stdlib Require Import Lists.List Arith.PeanoNat ZArith.ZArith micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclLineCode AguaLFrontDeclCoreObjectState.
Import ListNotations X64Words AguaL AguaLFrontDeclLineCode AguaLFrontDeclCoreObjectState.
Unset Implicit Arguments.
Module AguaLFrontDeclLineSlots.
Definition declLineValueState s values:=
 setLoc(setLoc(setLocs s[14%nat;2%nat;3%nat;4%nat;5%nat;6%nat;7%nat;8%nat;9%nat]values)0(hd(W 0)values))1(W 0).
Lemma decl_line_value_frame m endpoint s values:
 heap s=m->hd(W 0)values=W(Z.of_nat endpoint)->CoreObjectFrame m endpoint false(declLineValueState s values).
Proof. intros Heap Header;constructor;cbn[declLineValueState setLoc setLocs heap locals Nat.eqb];assumption||reflexivity. Qed.
Lemma decl_line_value_current s values:List.length values=9%nat->declLineCurrent(declLineValueState s values)=tl values.
Proof.
 destruct values as[|a[|b[|c[|d[|e[|f[|g[|h[|i rest]]]]]]]]];cbn[List.length];try discriminate.
 intro Count;assert(Rest:rest=[]).
 { apply length_zero_iff_nil;lia. }
 subst rest;reflexivity.
Qed.
End AguaLFrontDeclLineSlots.
Print Assumptions AguaLFrontDeclLineSlots.decl_line_value_current.
