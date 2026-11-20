(** Real interning hit, return and preparation retain exact input words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool.
From ConLeche Require Import X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaTripleExprLayout
 AguaLArenaTripleInternCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Import ListNotations X64Words X64CompilerBin AguaL AguaLArenaMemory AguaLArenaTripleExprLayout
 AguaLArenaTripleInternCode AguaLArenaPackedInternCode AguaLArenaPackedInternControl.
Unset Implicit Arguments.
Module AguaLArenaTripleInternControl.
Local Opaque U W eqb.
Theorem triple_hit_zero p k base s:locals s 5=W 0->step p k(tripleHit base)s=Ok(Normal,s).
Proof. intro Zero;cbn[tripleHit step evalC evalCmp evalE bind];rewrite Zero,X64Words.eqb_refl;reflexivity. Qed.
Theorem triple_hit_one p k base s:locals s 5=W 1->step p k(tripleHit base)s=Ok(Returned[add base(locals s 6)],s).
Proof. intro One;cbn[tripleHit step evalC evalCmp evalE bind];rewrite One,one_zero_eqb;reflexivity. Qed.
Theorem triple_return p k base s:step p k(tripleReturn base)s=Ok(Returned[add base(locals s 6)],s).
Proof. reflexivity. Qed.
Definition triplePrepared kind s(on:bool):=
 let start:=setLoc(setLoc s 3(fnvTriple(locals s 0)(locals s 1)(locals s 2)))4(W 0)in
 if on then setLoc start 4(tripleSkip kind(locals s 0)(locals s 1)(locals s 2))else start.
Theorem triple_intern_prepare kind p k findName pushName pb sb s on r final:
 negb(eqb(readWord(heap s)(tier0 1)(W 1))(W 0))=on->
 step p k(tripleInternBody kind findName pushName pb sb)s=Ok(r,final)->
 step p k(tripleInternTail findName pushName pb sb)(triplePrepared kind s on)=Ok(r,final).
Proof.
 intros Open Run.
 change(step p k(Seq(Ite packedOpen(Assign 4(tripleSkipExpr kind))Skip)(tripleInternTail findName pushName pb sb))
 (setLoc(setLoc s 3(fnvTriple(locals s 0)(locals s 1)(locals s 2)))4(W 0))=Ok(r,final))in Run.
 set(start:=setLoc(setLoc s 3(fnvTriple(locals s 0)(locals s 1)(locals s 2)))4(W 0))in *.
 cbn[step]in Run;destruct(evalC packedOpen start)as[opened|err]eqn:Opened;cbn[bind]in Run;[|discriminate].
 assert(On:opened=on)by(apply packed_open_read with(s:=start);assumption).
 subst opened;destruct on;destruct kind;exact Run.
Qed.
End AguaLArenaTripleInternControl.
Print Assumptions AguaLArenaTripleInternControl.triple_intern_prepare.
