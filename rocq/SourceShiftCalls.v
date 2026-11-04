(** Success-aware bind relators and the six recursive-call interfaces for
    source depth bisimulation. These records are induction hypotheses; they
    introduce no axioms and must be established at the actual pure knot. *)
From ConLeche Require Import Syntax BlockInstall CoreReduction SourceFrame SourceShift.
Unset Implicit Arguments.
Module SourceShiftCalls.
Import BlockInstallation SourceFrame SourceShift.
Definition mapResult{A B}(f:A->B)(x:Result A):Result B:=match x with inl err=>inl err|inr a=>ret(f a)end.
Lemma map_ret:forall A B(f:A->B)a,mapResult f(ret a)=ret(f a).
Proof. reflexivity. Qed.
Lemma bind_map:forall A A' B B'(f:A->A')(g:B->B')(x:Result A)(x':Result A')(k:A->Result B)(k':A'->Result B'),
  x'=mapResult f x ->(forall a,x=ret a ->k'(f a)=mapResult g(k a)) ->
  bind x' k'=mapResult g(bind x k).
Proof. intros A A' B B' f g[err|a]x' k k' hx hk;subst x';[reflexivity|apply hk;reflexivity]. Qed.
Lemma bind_same:forall A A' B(f:A->A')(x:Result A)(x':Result A')(k:A->Result B)(k':A'->Result B),
  x'=mapResult f x ->(forall a,x=ret a ->k'(f a)=k a) ->bind x' k'=bind x k.
Proof. intros A A' B f[err|a]x' k k' hx hk;subst x';[reflexivity|apply hk;reflexivity]. Qed.
Lemma bind_equal:forall A B(x:Result A)(k k':A->Result B),
  (forall a,x=ret a ->k' a=k a) ->bind x k'=bind x k.
Proof. intros A B[err|a]k k' h;[reflexivity|apply h;reflexivity]. Qed.
Definition UnaryShift(f:nat->Expr->Result Expr):Prop:=forall p d e,p<=d ->Frame d e ->
  f(S d)(shift p e)=mapResult(shift p)(f d e).
Definition BinaryShift(f:nat->Expr->Expr->Result bool):Prop:=forall p d a b,p<=d ->Frame d a ->Frame d b ->
  f(S d)(shift p a)(shift p b)=f d a b.
Definition UnaryFrames(f:nat->Expr->Result Expr):Prop:=forall d e v,Frame d e ->f d e=ret v ->Frame d v.
Record Shift env(r:CoreReduction.Calls):Prop:=mkShift{
  core_shift:forall cheap,UnaryShift(CoreReduction.whnfCore r cheap env);
  normal_shift:UnaryShift(CoreReduction.whnf r env);
  full_shift:UnaryShift(CoreReduction.infer r env);
  equal_shift:BinaryShift(CoreReduction.defeq r env);
  eager_shift:BinaryShift(CoreReduction.defeqE r env);
  io_shift:UnaryShift(CoreReduction.inferIO r env)
}.
Record Frames env(r:CoreReduction.Calls):Prop:=mkFrames{
  core_frames:forall cheap,UnaryFrames(CoreReduction.whnfCore r cheap env);
  normal_frames:UnaryFrames(CoreReduction.whnf r env);
  full_frames:UnaryFrames(CoreReduction.infer r env);
  io_frames:UnaryFrames(CoreReduction.inferIO r env)
}.
Theorem io_view_shift:forall env r,Shift env r ->Shift env(CoreReduction.ioView r).
Proof.
  intros env r h;constructor;cbn[CoreReduction.ioView CoreReduction.whnfCore CoreReduction.whnf CoreReduction.infer CoreReduction.defeq CoreReduction.defeqE CoreReduction.inferIO].
  - exact(core_shift env r h).
  - exact(normal_shift env r h).
  - exact(io_shift env r h).
  - exact(equal_shift env r h).
  - exact(eager_shift env r h).
  - exact(io_shift env r h).
Qed.
Theorem io_view_frames:forall env r,Frames env r ->Frames env(CoreReduction.ioView r).
Proof.
  intros env r h;constructor;cbn[CoreReduction.ioView CoreReduction.whnfCore CoreReduction.whnf CoreReduction.infer CoreReduction.inferIO].
  - exact(core_frames env r h).
  - exact(normal_frames env r h).
  - exact(io_frames env r h).
  - exact(io_frames env r h).
Qed.
End SourceShiftCalls.
Print Assumptions SourceShiftCalls.bind_map.
Print Assumptions SourceShiftCalls.io_view_shift.
