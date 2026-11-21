(** Complete successful declaration-kind classification. The safety and
    hint restrictions are consequences of the actual original classifier. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool micromega.Lia.
From ConLeche Require Import X64Words AguaL AguaLFrontDeclKindCode.
Import ListNotations X64Words AguaL AguaLFrontDeclKindCode.
Open Scope Z_scope.
Unset Implicit Arguments.
Module AguaLFrontDeclKindAccepted.
Local Opaque U W.
Inductive DeclKindAccepted(tag hint height flags:word):list word->Prop:=
| KindAxiom:U tag=20->U flags=0->DeclKindAccepted tag hint height flags[W 1;W 0]
| KindDefinition:U tag=21->U flags=1->1<=U hint<=3->
 (U hint=3->U height<>18446744073709551615)->DeclKindAccepted tag hint height flags[W 2;hint]
| KindTheorem:U tag=22->DeclKindAccepted tag hint height flags[W 3;W 0]
| KindOpaque:U tag=23->U flags=0->DeclKindAccepted tag hint height flags[W 4;W 0]
| KindQuotient:U tag=24->1<=U flags<=4->DeclKindAccepted tag hint height flags[W 5;flags].
Theorem decl_kind_accepted tag hint height flags values:
 declKindValues tag hint height flags=Ok values->DeclKindAccepted tag hint height flags values.
Proof.
 unfold declKindValues;destruct(U tag=?20)eqn:Ax.
 - apply Z.eqb_eq in Ax;destruct(U flags=?0)eqn:Safe;cbn[negb];[|destruct(U flags=?1);discriminate].
   intro Run;injection Run as Same;subst values;apply KindAxiom;[exact Ax|apply Z.eqb_eq;exact Safe].
 - destruct(U tag=?21)eqn:Def.
   + apply Z.eqb_eq in Def;destruct(U flags=?1)eqn:Safe;cbn[negb];[|destruct(U flags=?2);[discriminate|destruct(U flags=?0);discriminate]].
     destruct((U hint=?0)||(3<?U hint))eqn:Hint;[discriminate|].
     destruct((U hint=?3)&&(U height=?18446744073709551615))eqn:Height;[discriminate|].
     intro Run;injection Run as Same;subst values;apply KindDefinition;[exact Def|apply Z.eqb_eq;exact Safe| |].
     * apply orb_false_iff in Hint;destruct Hint as[Nonzero Upper];apply Z.eqb_neq in Nonzero;apply Z.ltb_ge in Upper;pose proof(U_range hint);lia.
     * intro Regular;rewrite Regular,Z.eqb_refl in Height;cbn[andb]in Height;apply Z.eqb_neq;exact Height.
   + destruct(U tag=?22)eqn:Thm.
     * intro Run;injection Run as Same;subst values;apply KindTheorem,Z.eqb_eq;exact Thm.
     * destruct(U tag=?23)eqn:Opq.
       -- apply Z.eqb_eq in Opq;destruct(U flags=?0)eqn:Safe;cbn[negb];[|destruct(U flags=?1);discriminate].
          intro Run;injection Run as Same;subst values;apply KindOpaque;[exact Opq|apply Z.eqb_eq;exact Safe].
       -- destruct(U tag=?24)eqn:Quo;[|discriminate].
          destruct(U flags=?5);[discriminate|];destruct((U flags=?0)||(4<?U flags))eqn:Kind;[discriminate|].
          intro Run;injection Run as Same;subst values;apply KindQuotient;[apply Z.eqb_eq;exact Quo|].
          apply orb_false_iff in Kind;destruct Kind as[Nonzero Upper];apply Z.eqb_neq in Nonzero;apply Z.ltb_ge in Upper;pose proof(U_range flags);lia.
Qed.
Theorem decl_kind_definition_safe hint height:
 1<=U hint<=3->(U hint=3->U height<>18446744073709551615)->
 declKindValues(W 21)hint height(W 1)=Ok[W 2;hint].
Proof.
 intros Hint Height.
 change((if (U hint=?0)||(3<?U hint)then Error(Aborted(W 0))else
 if (U hint=?3)&&(U height=?18446744073709551615)then Error(Aborted(W 0))else Ok[W 2;hint])=Ok[W 2;hint]).
 rewrite(proj2(Z.eqb_neq (U hint) 0)ltac:(lia)),(proj2(Z.ltb_ge 3 (U hint))ltac:(lia));cbn[orb].
 destruct(U hint=?3)eqn:Regular;[apply Z.eqb_eq in Regular;rewrite(proj2(Z.eqb_neq _ _)(Height Regular))|];reflexivity.
Qed.
End AguaLFrontDeclKindAccepted.
Print Assumptions AguaLFrontDeclKindAccepted.decl_kind_accepted.
