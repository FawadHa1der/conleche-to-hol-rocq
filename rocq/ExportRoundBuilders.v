(** Error-polymorphic source table-entry builders. ExprRec stores literal
    bytes in this port; the bad-byte branch is unreachable for scanned strings
    and is an explicit representation extension outside valid source Strings. *)
From Stdlib Require Import Lists.List.
From ConLeche Require Import Syntax ScanTypes Scan ExportC ScanStringValidity.
Import ListNotations ScanTypes.
Unset Implicit Arguments.
Module ExportRoundBuilders.
Section Builders.
Variable E:Type.
Definition Result(A:Type):=(E+A)%type.
Definition bind {A B} (r : Result A) (f : A -> Result B) : Result B :=
  match r with inl e => inl e | inr a => f a end.
Notation "x <- r ;; e" := (bind r (fun x => e)) (at level 100, r at next level, right associativity).
Notation "r >>= f" := (bind r f) (at level 100, right associativity).
Notation "r ;;_ e" := (bind r (fun _ => e)) (at level 100, right associativity).
Fixpoint mapM {A B} (f : A -> Result B) (xs : list A) : Result (list B) :=
  match xs with [] => inr [] | x :: xs => y <- f x ;; ys <- mapM f xs ;; inr (y::ys) end.
Record Lk:=mkLk{name:nat->Result Name;level:nat->Result Level;expr:nat->Result Expr}.
Definition nameOf (L : Lk) r : Result Name :=
  match r with NRStr pre s => n <- name L pre ;; inr (NStr n s)
    | NRNum pre n => p <- name L pre ;; inr (NNum p n) end.
Definition levelOf (L : Lk) r : Result Level :=
  match r with LRSucc u => u' <- level L u ;; inr (LSucc u')
  | LRMax a b => a' <- level L a ;; b' <- level L b ;; inr (LMax a' b')
  | LRIMax a b => a' <- level L a ;; b' <- level L b ;; inr (LIMax a' b')
  | LRParam n => n' <- name L n ;; inr (LParam n') end.
Definition exprOf (bad:E) (L : Lk) r : Result Expr :=
  match r with
  | ERBvar k => inr (EBVar k)
  | ERSort u => u' <- level L u ;; inr (ESort u')
  | ERConst n us => n' <- name L n ;; us' <- mapM (level L) us ;; inr (EConst n' us')
  | ERApp f a => f' <- expr L f ;; a' <- expr L a ;; inr (EApp f' a')
  | ERLam t b => t' <- expr L t ;; b' <- expr L b ;; inr (ELam t' b')
  | ERForall t b => t' <- expr L t ;; b' <- expr L b ;; inr (EForall t' b')
  | ERLet t v b => t' <- expr L t ;; v' <- expr L v ;; b' <- expr L b ;; inr (ELet t' v' b')
  | ERProj n i s => n' <- name L n ;; s' <- expr L s ;; inr (EProj n' i s')
  | ERNatVal n => inr (ELit (LitNat n))
  | ERStrVal s => match Scan.decodeUTF8 s with Some cs => inr (ELit (LitStr cs))
      | None => inl bad end
  end.
End Builders.
Definition fromExport(L:ExportC.Lk):=mkLk ExportC.Failure(ExportC.name L)(ExportC.level L)(ExportC.expr L).
Theorem name_source L r:nameOf ExportC.Failure(fromExport L)r=ExportC.nameOf L r.
Proof. reflexivity. Qed.
Theorem level_source L r:levelOf ExportC.Failure(fromExport L)r=ExportC.levelOf L r.
Proof. reflexivity. Qed.
Theorem expr_source L r:exprOf ExportC.Failure(ExportC.ParseFailure ExportC.InvalidStringLiteral)(fromExport L)r=ExportC.exprOf L r.
Proof. reflexivity. Qed.
Theorem valid_literal E bad(L:Lk E)bytes chars:Scan.decodeUTF8 bytes=Some chars->
 exprOf E bad L(ERStrVal bytes)=inr(ELit(LitStr chars)).
Proof. intro Decoded;unfold exprOf;rewrite Decoded;reflexivity. Qed.
Theorem valid_error_irrelevant E bad other(L:Lk E)r:ScanStringValidity.expression r->exprOf E bad L r=exprOf E other L r.
Proof.
 destruct r;intro Valid;try reflexivity;cbn[ScanStringValidity.expression]in Valid;unfold Scan.validUTF8 in Valid.
 unfold exprOf;destruct(Scan.decodeUTF8 s);[reflexivity|discriminate].
Qed.
End ExportRoundBuilders.
Print Assumptions ExportRoundBuilders.expr_source.
Print Assumptions ExportRoundBuilders.valid_error_irrelevant.
