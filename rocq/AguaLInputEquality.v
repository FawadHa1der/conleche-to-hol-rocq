(** Decidable equality of the complete finite L syntax, used only to check
    exact specialization against the pinned original function bodies. *)
From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat Bool.Bool ZArith.ZArith.
From ConLeche Require Import X64Words X64CompilerBin AguaL.
Import ListNotations X64Words X64CompilerBin AguaL.
Unset Implicit Arguments.
Module AguaLInputEquality.
Definition bits_dec n:forall a b:bits n,{a=b}+{a<>b}.
Proof.
 intros a b;destruct(Z.eq_dec(unsigned n a)(unsigned n b))as[Same|Different].
 - left;apply unsigned_injective;exact Same.
 - right;intro Same;subst b;apply Different;reflexivity.
Defined.
(** Boolean list comparison avoids constructing a nested equality proof
    for every occurrence of the complete built-in ROM during kernel reduction. *)
Fixpoint byteListEq(a b:list byte):bool:=match a,b with
 |[],[]=>true|x::xs,y::ys=>if bits_dec 8 x y then byteListEq xs ys else false|_,_=>false end.
Theorem byte_list_equal a b:byteListEq a b=true<->a=b.
Proof.
 revert b;induction a as[|x xs IH];intros[|y ys];cbn[byteListEq].
 - split;intro Same;reflexivity.
 - split;discriminate.
 - split;discriminate.
 - destruct(bits_dec 8 x y)as[Same|Different].
   + subst y;rewrite IH;split;intro Same;[subst ys;reflexivity|injection Same;trivial].
   + split;[discriminate|intro Same;injection Same as Same Rest;contradiction].
Qed.
Definition bytes_dec:forall a b:list byte,{a=b}+{a<>b}.
Proof.
 intros a b;destruct(byteListEq a b)eqn:Equal.
 - left;apply byte_list_equal;exact Equal.
 - right;intro Same;apply (proj2(byte_list_equal a b))in Same;rewrite Same in Equal;discriminate.
Defined.
Definition binary_dec:forall a b:binop,{a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition comparison_dec:forall a b:cmp,{a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition byte_source_dec:forall a b:bsrc,{a=b}+{a<>b}.
Proof. decide equality;first[apply bytes_dec|apply Nat.eq_dec]. Defined.
Definition expression_dec:forall a b:expr,{a=b}+{a<>b}.
Proof.
 decide equality;try apply Nat.eq_dec;try apply Bool.bool_dec;try apply binary_dec;try apply comparison_dec;try apply byte_source_dec;
 first[apply(bits_dec 64)|apply bytes_dec].
Defined.
Definition array_dec:forall a b:warr,{a=b}+{a<>b}.
Proof. decide equality;first[apply Nat.eq_dec|apply expression_dec]. Defined.
Definition condition_dec:forall a b:cond,{a=b}+{a<>b}.
Proof. decide equality;first[apply comparison_dec|apply expression_dec]. Defined.
Definition statement_dec:forall a b:stmt,{a=b}+{a<>b}.
Proof.
 decide equality;try apply Nat.eq_dec;try apply string_dec;try apply expression_dec;try apply condition_dec;try apply array_dec;try apply byte_source_dec;
 first[apply bytes_dec|apply list_eq_dec;first[apply Nat.eq_dec|apply expression_dec]].
Defined.
Definition function_dec:forall a b:fundecl,{a=b}+{a<>b}.
Proof. decide equality;first[apply Nat.eq_dec|apply statement_dec]. Defined.
Definition functionEq a b:=if function_dec a b then true else false.
Theorem function_equal a b:functionEq a b=true->a=b.
Proof. unfold functionEq;destruct(function_dec a b)as[Same|Different];[exact(fun _=>Same)|discriminate]. Qed.
End AguaLInputEquality.
Print Assumptions AguaLInputEquality.function_equal.
