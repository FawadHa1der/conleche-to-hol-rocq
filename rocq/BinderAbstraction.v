(** Bulk closing of a binder telescope equals the source's repeated
    single-variable abstraction. The algebra holds for arbitrary syntax,
    including open terms; annotations remain leaves as in the source. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat micromega.Lia.
From ConLeche Require Import Syntax BlockInstall CachedPrimitiveSyntax.
Import ListNotations.
Unset Implicit Arguments.
Module BinderAbstraction.
Import BlockInstallation CachedPrimitiveSyntax.
Theorem zero:forall e d c,abstractRange d 0 e c=e.
Proof.
  induction e;intros d c;cbn[abstractRange];try reflexivity;try(f_equal;auto;fail).
  assert(h:(d<=?n)&&(n<?d+0)=false).
  { apply andb_false_iff;destruct(Nat.le_gt_cases d n);[right;apply Nat.ltb_ge;lia|left;apply Nat.leb_gt;lia]. }
  rewrite h;reflexivity.
Qed.
Theorem successor:forall e d k c,abstractRange d(S k)e c=
  abstractRange d k(abstract1 e(d+k)c)(S c).
Proof.
  induction e;intros d k c;cbn[abstractRange abstract1];try reflexivity;try(f_equal;auto;fail).
  destruct(Nat.eqb n(d+k))eqn:he.
  - apply Nat.eqb_eq in he;subst n.
    assert(hd:(d<=?d+k)=true)by(apply Nat.leb_le;lia).
    assert(hk:(d+k<?d+S k)=true)by(apply Nat.ltb_lt;lia).
    rewrite hd,hk;cbn[andb abstractRange];f_equal;lia.
  - apply Nat.eqb_neq in he;cbn[abstractRange].
    destruct(d<=?n)eqn:hd;[|reflexivity].
    apply Nat.leb_le in hd;cbn[andb].
    destruct(n<?d+S k)eqn:hs.
    + apply Nat.ltb_lt in hs.
      assert(hk:(n<?d+k)=true)by(apply Nat.ltb_lt;lia);rewrite hk;f_equal;lia.
    + apply Nat.ltb_ge in hs.
      assert(hk:(n<?d+k)=false)by(apply Nat.ltb_ge;lia);rewrite hk;reflexivity.
Qed.
Fixpoint rebuild d stk j cur:=match stk with
  |[]=>cur|ty::rest=>rebuild d rest(j-1)(EForall(abstractRange d j ty 0)cur)end.
Fixpoint wrap d stk j cur:=match stk with
  |[]=>cur|ty::rest=>wrap d rest(j-1)(EForall ty(abstract1 cur(d+j)0))end.
Theorem rebuild_wrap:forall stk d j bt,length stk=S j ->
  rebuild d stk j(abstractRange d(S j)bt 0)=wrap d stk j bt.
Proof.
  induction stk as[|ty stk ih];intros d j bt hlen;[discriminate|].
  cbn[rebuild wrap];destruct stk as[|next stk].
  - cbn[length]in hlen;assert(j=0)by lia;subst j.
    cbn[rebuild wrap];rewrite successor,!zero;reflexivity.
  - assert(hj:S(j-1)=j)by(cbn[length]in hlen;lia).
    rewrite <-(ih d(j-1)(EForall ty(abstract1 bt(d+j)0)))by(cbn[length]in *;lia).
    rewrite hj;cbn[abstractRange];rewrite <-successor;reflexivity.
Qed.
Theorem rebuild_length:forall stk d bt,
  rebuild d stk(length stk-1)(abstractRange d(length stk)bt 0)=wrap d stk(length stk-1)bt.
Proof.
  intros[|ty stk]d bt;[apply zero|].
  cbn[length];replace(S(length stk)-1)with(length stk)by lia.
  apply rebuild_wrap;reflexivity.
Qed.
End BinderAbstraction.
Print Assumptions BinderAbstraction.successor.
Print Assumptions BinderAbstraction.rebuild_length.
