#!/usr/bin/env python3
"""Exercise the local search CLI across all six topic groups."""

import subprocess
import sys
import unittest
from pathlib import Path


FIND = Path(__file__).with_name("find.py").resolve()


class SearchTests(unittest.TestCase):
    def run_query(self, *args, status=0):
        run = subprocess.run([sys.executable, "-B", str(FIND), *args], capture_output=True,
                             text=True, encoding="utf-8", check=False)
        self.assertEqual(run.returncode, status, run.stderr)
        if status != 2:
            self.assertEqual(run.stderr, "")
        return [line.split("\t") for line in run.stdout.splitlines()]

    def test_exact_across_groups(self):
        for name, module in (
            ("M7a1D.parabolic_periodic_comparison", "OneDim.ParabolicEngine"),
            ("M6a2D.polarPullback_laplacian_eq", "TwoDim.Coordinates"),
            ("M6bSpecCtrl.given_interface_value_control_inversion", "SpectralControl.BoundaryControl"),
            ("M7Full.routeFramework", "Router.Router2D"),
            ("M8aRobinQL.routeM8a", "Router.M8aExtension"),
            ("M8bCoupledRoots.routeM8b", "Router.M8bExtension"),
        ):
            with self.subTest(name=name):
                row, = self.run_query("--exact", name)
                self.assertEqual(row[0], name)
                self.assertTrue(row[1].endswith("." + module), row)

    def test_scalar_elliptic_dirichlet_entries(self):
        for name, module in (
            ("M8bCoupledRoots.elliptic_1d_monotone_barrier_extremal", "CoupledRoots.Core"),
            ("M8bCoupledRoots.elliptic_1d_single_corner_barrier_exists", "CoupledRoots.ScalarCornerDirichlet"),
            ("M8bCoupledRoots.M8bRequest.scalarCornerBarrierExists", "Router.M8bExtension"),
            ("M7a1D.elliptic_1d_drift_semilinear_exists", "OneDim.DriftDirichlet"),
            ("M7a1D.elliptic_1d_drift_linear_exists_unique", "OneDim.DriftDirichlet"),
            ("M7a1D.elliptic_1d_drift_transmission_exists_unique", "OneDim.DriftTransmission"),
            ("M7a1D.Transmission.comparison", "OneDim.TransmissionWeakComparison"),
            ("M7a1D.elliptic_1d_drift_single_corner_barrier_exists", "OneDim.DriftCornerDirichlet"),
            ("M7a1D.CompositeJet.jetDifferenceCore", "OneDim.CompositeJetDifference"),
            ("M6a2D.StripPoly.poly_allPositive", "TwoDim.StripPolyAsymptotics"),
            ("M6a2D.AdvectiveStrip.balanced_allPositive", "TwoDim.AsymmetricStripLayers"),
            ("M6a2D.AdvectiveStrip.strong_allPositive", "TwoDim.AsymmetricStripLayers"),
            ("M6a2D.AdvectiveAnnulus.annulus_polar_cartesian_bridge", "TwoDim.AnnulusFourierSeries"),
            ("M6a2D.AdvectiveAnnulus.annulus_balanced_allPositive", "TwoDim.AnnulusAsymmetricLayers"),
            ("M6a2D.AdvectiveAnnulus.annulus_strong_outflow_uniform_error", "TwoDim.AnnulusAsymmetricLayers"),
            ("M6a2D.Nonlinear2D.semilinear_strip_exists_unique_poly", "TwoDim.WeightedFourierAlgebra"),
            ("M6a2D.Nonlinear2D.nonlinear_balanced_allPositive", "TwoDim.NonlinearAsymmetricLayers"),
            ("M6a2D.Nonlinear2D.nonlinear_strong_outflow_uniform_error", "TwoDim.NonlinearAsymmetricLayers"),
            ("M6a2D.Nonlinear2D.quasilinear_outflow_barrier_error", "TwoDim.NonlinearAsymmetricLayers"),
            ("M6a2D.NonlinearAnnulus.annulus_nonlinear_polar_cartesian_bridge", "TwoDim.AnnulusNonlinearEngine"),
            ("M6a2D.NonlinearAnnulus.annulus_semilinear_exists_unique_poly", "TwoDim.AnnulusNonlinearEngine"),
            ("M6a2D.NonlinearAnnulus.annulus_nonlinear_balanced_allPositive", "TwoDim.AnnulusNonlinearLayers"),
            ("M6a2D.NonlinearAnnulus.annulus_nonlinear_strong_outflow_uniform_error", "TwoDim.AnnulusNonlinearLayers"),
            ("M6a2D.NonlinearAnnulus.annulus_quasilinear_outflow_barrier_error", "TwoDim.AnnulusNonlinearLayers"),
        ):
            with self.subTest(name=name):
                row, = self.run_query("--exact", name)
                self.assertEqual(row[0], name)
                self.assertTrue(row[1].endswith("." + module), row)

    def test_interior_layer_entry_points(self):
        module = "SingularPerturbation.Framework.OneDim.BoundaryLayerTools"
        path = module.replace(".", "/") + ".lean"
        lines = (FIND.parents[1] / path).read_text(encoding="utf-8").splitlines()
        for suffix in ("", "_on_Ioc"):
            short_name = "two_region_interior_layer_asymptotic_error" + suffix
            name = "M7a1D.Asymptotics." + short_name
            with self.subTest(name=name):
                row, = self.run_query("--exact", name)
                line, = (i for i, line in enumerate(lines, 1) if line.startswith(f"theorem {short_name} "))
                self.assertEqual(row, [name, module, "theorem", f"{path}:{line}"])

    def test_module_filter_alone(self):
        rows = self.run_query("--module", "tWoDiM.cOoRdInAtEs")
        self.assertGreater(len(rows), 1)
        self.assertTrue(all(r[1].endswith(".TwoDim.Coordinates") for r in rows))

    def test_chinese_keywords(self):
        for word, module in (
            ("耦合系统", "CoupledRoots.CoupledSystems"), ("重根", "CoupledRoots.MultipleRootsExchange"),
            ("相交根", "CoupledRoots.MultipleRootsExchange"), ("谱逃逸", "SpectralControl.SpectralStability"),
            ("移动界面", "Quasilinear.Interface"), ("拟线性", "Quasilinear.Core"),
            ("极坐标", "TwoDim.Coordinates"), ("管状坐标", "TwoDim.Coordinates"),
            ("梯度能量", "SpectralControl.GradientEnergyL1"), ("边界控制", "SpectralControl.BoundaryControl"),
            ("通用路由", "Router.Router2D"),
            ("折角", "OneDim.DriftCornerDirichlet"), ("渐近", "OneDim.BoundaryLayerTools"),
        ):
            with self.subTest(word=word):
                self.assertTrue(any(r[1].endswith("." + module) for r in self.run_query(word)))

    def test_english_filters(self):
        rows = self.run_query("rObIn", "periodic", "--module", "Quasilinear.RobinPeriodicExistence")
        self.assertIn("M8aRobinQL.parabolic_periodic_robin_exists_unique", {r[0] for r in rows})
        self.assertTrue(all(r[1].endswith(".Quasilinear.RobinPeriodicExistence") for r in rows))
        self.assertTrue(any("CriticalNeumannEngine" in r[1] for r in self.run_query("nEuMaNn")))
        rows = self.run_query("parabolic_periodic_comparison", "--module", "OneDim.ParabolicEngine")
        self.assertTrue(any(r[0] == "M7a1D.parabolic_periodic_comparison" for r in rows))

    def test_negative_controls(self):
        self.assertEqual(self.run_query("nonexistent-ζ-330411", status=1), [])
        self.assertEqual(self.run_query("--exact", "m8bcoupledroots.routem8b", status=1), [])
        self.assertEqual(self.run_query("--module", "UnlistedModule", status=1), [])
        self.assertEqual(self.run_query("--exact", "M8bCoupledRoots.routeM8b",
                                        "--module", "OneDim", status=1), [])


if __name__ == "__main__":
    unittest.main(verbosity=2)
