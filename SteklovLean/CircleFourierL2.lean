module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

/-
Copyright (c) 2026 Igor Kozyrev. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Igor Kozyrev
-/

@[expose] public section

/-!
# The genuine L2 Fourier bridge on the round circle

Mathlib's AddCircle Fourier basis identifies actual complex L2 functions on the round circle
with square-summable integer coefficient sequences. This module records that bridge explicitly
for the period 2*pi used by the Paper 1 cylindrical end.

This is only the L2 bridge. It neither constructs the weighted Sobolev scales on the paper
surface nor proves that a harmonic function on a regular end admits the needed differentiated
Fourier expansion.
-/

open MeasureTheory
open scoped ComplexConjugate
open scoped Interval

noncomputable section

namespace SteklovLean.CircleFourierL2

instance circleFact : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩


end SteklovLean.CircleFourierL2

namespace SteklovLean.CircleFourierL2


end SteklovLean.CircleFourierL2


section AxiomCheck


end AxiomCheck
