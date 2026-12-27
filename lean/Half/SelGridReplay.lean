import Half.SelGridJoin
import Half.Box200_40
import Half.Box240_40
import Half.Box200_60
import Half.Box200_70
import Half.Box220_60
import Half.Box220_70
import Half.Box240_60
import Half.Box280_60
import Half.Box200_80
import Half.Box240_80
import Half.Box280_80
import Half.Box200_100
import Half.Box240_100
import Half.Box280_100
import Half.Box320_100
import Half.Box200_120
import Half.Box240_120
import Half.Box280_120
import Half.Box320_120
import Half.Box360_120
import Half.Box200_140
import Half.Box240_140
import Half.Box280_140
import Half.Box320_140
import Half.Box360_140
import Half.Box200_160
import Half.Box260_160
import Half.Box300_160
import Half.Box330_160
import Half.Box360_160
import Half.Box390_160
import Half.Box420_160
import Half.Box200_190
import Half.Box260_190
import Half.Box300_190
import Half.Box330_190
import Half.Box360_190
import Half.Box390_190
import Half.Box420_190
import Half.Box450_190
import Half.Box200_220
import Half.Box260_220
import Half.Box300_220
import Half.Box330_220
import Half.Box330_230
import Half.Box330_240
import Half.Box345_220
import Half.Box345_230
import Half.Box345_240
import Half.Box360_220
import Half.Box360_230
import Half.Box360_240
import Half.Box375_220
import Half.Box375_230
import Half.Box375_240
import Half.Box390_220
import Half.Box420_220
import Half.Box450_220
import Half.Box490_220
import Half.Box200_250
import Half.Box260_250
import Half.Box300_250
import Half.Box330_250
import Half.Box330_260
import Half.Box330_270
import Half.Box345_250
import Half.Box345_260
import Half.Box345_270
import Half.Box360_250
import Half.Box360_260
import Half.Box360_270
import Half.Box375_250
import Half.Box375_260
import Half.Box375_270
import Half.Box390_250
import Half.Box390_260
import Half.Box390_270
import Half.Box405_250
import Half.Box405_260
import Half.Box405_270
import Half.Box420_250
import Half.Box450_250
import Half.Box490_250
import Half.Box280_280
import Half.Box300_280
import Half.Box320_280
import Half.Box340_280
import Half.Box360_280
import Half.Box360_285
import Half.Box370_280
import Half.Box370_285
import Half.Box380_280
import Half.Box380_285
import Half.Box390_280
import Half.Box390_285
import Half.Box400_280
import Half.Box420_280
import Half.Box440_280
import Half.Box460_280
import Half.Box480_280
import Half.Box500_280
import Half.Box520_280
import Half.Box290_290
import Half.Box310_290
import Half.Box330_290
import Half.Box350_290
import Half.Box370_290
import Half.Box390_290
import Half.Box390_295
import Half.Box400_290
import Half.Box400_295
import Half.Box410_290
import Half.Box430_290
import Half.Box450_290
import Half.Box470_290
import Half.Box490_290
import Half.Box510_290
import Half.Box530_290
import Half.Box300_300
import Half.Box320_300
import Half.Box340_300
import Half.Box360_300
import Half.Box360_305
import Half.Box370_300
import Half.Box370_305
import Half.Box380_300
import Half.Box380_305
import Half.Box390_300
import Half.Box390_305
import Half.Box400_300
import Half.Box420_300
import Half.Box440_300
import Half.Box460_300
import Half.Box480_300
import Half.Box500_300
import Half.Box520_300
import Half.Box540_300
import Half.Box310_310
import Half.Box330_310
import Half.Box350_310
import Half.Box370_310
import Half.Box390_310
import Half.Box390_315
import Half.Box400_310
import Half.Box400_315
import Half.Box410_310
import Half.Box410_315
import Half.Box420_310
import Half.Box420_315
import Half.Box430_310
import Half.Box430_315
import Half.Box440_310
import Half.Box440_315
import Half.Box450_310
import Half.Box470_310
import Half.Box490_310
import Half.Box510_310
import Half.Box530_310
import Half.Box320_320
import Half.Box340_320
import Half.Box360_320
import Half.Box380_320
import Half.Box400_320
import Half.Box420_320
import Half.Box420_325
import Half.Box430_320
import Half.Box430_325
import Half.Box440_320
import Half.Box440_325
import Half.Box450_320
import Half.Box450_325
import Half.Box460_320
import Half.Box480_320
import Half.Box500_320
import Half.Box520_320
import Half.Box540_320

namespace Halfspace.Two.Sel.Middle
open Certificates
set_option maxHeartbeats 6000000
set_option maxRecDepth 100000
theorem grid_checked : Grid.Checked :=
  ⟨
    Grid.passed_of_check (d := B200_40.box200_40) B200_40.checked,
    Grid.passed_of_check (d := B240_40.box240_40) B240_40.checked,
    Grid.passed_of_check (d := B200_60.box200_60) B200_60.checked,
    Grid.passed_of_check (d := B200_70.box200_70) B200_70.checked,
    Grid.passed_of_check (d := B220_60.box220_60) B220_60.checked,
    Grid.passed_of_check (d := B220_70.box220_70) B220_70.checked,
    Grid.passed_of_check (d := B240_60.box240_60) B240_60.checked,
    Grid.passed_of_check (d := B280_60.box280_60) B280_60.checked,
    Grid.passed_of_check (d := B200_80.box200_80) B200_80.checked,
    Grid.passed_of_check (d := B240_80.box240_80) B240_80.checked,
    Grid.passed_of_check (d := B280_80.box280_80) B280_80.checked,
    Grid.passed_of_check (d := B200_100.box200_100) B200_100.checked,
    Grid.passed_of_check (d := B240_100.box240_100) B240_100.checked,
    Grid.passed_of_check (d := B280_100.box280_100) B280_100.checked,
    Grid.passed_of_check (d := B320_100.box320_100) B320_100.checked,
    Grid.passed_of_check (d := B200_120.box200_120) B200_120.checked,
    Grid.passed_of_check (d := B240_120.box240_120) B240_120.checked,
    Grid.passed_of_check (d := B280_120.box280_120) B280_120.checked,
    Grid.passed_of_check (d := B320_120.box320_120) B320_120.checked,
    Grid.passed_of_check (d := B360_120.box360_120) B360_120.checked,
    Grid.passed_of_check (d := B200_140.box200_140) B200_140.checked,
    Grid.passed_of_check (d := B240_140.box240_140) B240_140.checked,
    Grid.passed_of_check (d := B280_140.box280_140) B280_140.checked,
    Grid.passed_of_check (d := B320_140.box320_140) B320_140.checked,
    Grid.passed_of_check (d := B360_140.box360_140) B360_140.checked,
    Grid.passed_of_check (d := B200_160.box200_160) B200_160.checked,
    Grid.passed_of_check (d := B260_160.box260_160) B260_160.checked,
    Grid.passed_of_check (d := B300_160.box300_160) B300_160.checked,
    Grid.passed_of_check (d := B330_160.box330_160) B330_160.checked,
    Grid.passed_of_check (d := B360_160.box360_160) B360_160.checked,
    Grid.passed_of_check (d := B390_160.box390_160) B390_160.checked,
    Grid.passed_of_check (d := B420_160.box420_160) B420_160.checked,
    Grid.passed_of_check (d := B200_190.box200_190) B200_190.checked,
    Grid.passed_of_check (d := B260_190.box260_190) B260_190.checked,
    Grid.passed_of_check (d := B300_190.box300_190) B300_190.checked,
    Grid.passed_of_check (d := B330_190.box330_190) B330_190.checked,
    Grid.passed_of_check (d := B360_190.box360_190) B360_190.checked,
    Grid.passed_of_check (d := B390_190.box390_190) B390_190.checked,
    Grid.passed_of_check (d := B420_190.box420_190) B420_190.checked,
    Grid.passed_of_check (d := B450_190.box450_190) B450_190.checked,
    Grid.passed_of_check (d := B200_220.box200_220) B200_220.checked,
    Grid.passed_of_check (d := B260_220.box260_220) B260_220.checked,
    Grid.passed_of_check (d := B300_220.box300_220) B300_220.checked,
    Grid.passed_of_check (d := B330_220.box330_220) B330_220.checked,
    Grid.passed_of_check (d := B330_230.box330_230) B330_230.checked,
    Grid.passed_of_check (d := B330_240.box330_240) B330_240.checked,
    Grid.passed_of_check (d := B345_220.box345_220) B345_220.checked,
    Grid.passed_of_check (d := B345_230.box345_230) B345_230.checked,
    Grid.passed_of_check (d := B345_240.box345_240) B345_240.checked,
    Grid.passed_of_check (d := B360_220.box360_220) B360_220.checked,
    Grid.passed_of_check (d := B360_230.box360_230) B360_230.checked,
    Grid.passed_of_check (d := B360_240.box360_240) B360_240.checked,
    Grid.passed_of_check (d := B375_220.box375_220) B375_220.checked,
    Grid.passed_of_check (d := B375_230.box375_230) B375_230.checked,
    Grid.passed_of_check (d := B375_240.box375_240) B375_240.checked,
    Grid.passed_of_check (d := B390_220.box390_220) B390_220.checked,
    Grid.passed_of_check (d := B420_220.box420_220) B420_220.checked,
    Grid.passed_of_check (d := B450_220.box450_220) B450_220.checked,
    Grid.passed_of_check (d := B490_220.box490_220) B490_220.checked,
    Grid.passed_of_check (d := B200_250.box200_250) B200_250.checked,
    Grid.passed_of_check (d := B260_250.box260_250) B260_250.checked,
    Grid.passed_of_check (d := B300_250.box300_250) B300_250.checked,
    Grid.passed_of_check (d := B330_250.box330_250) B330_250.checked,
    Grid.passed_of_check (d := B330_260.box330_260) B330_260.checked,
    Grid.passed_of_check (d := B330_270.box330_270) B330_270.checked,
    Grid.passed_of_check (d := B345_250.box345_250) B345_250.checked,
    Grid.passed_of_check (d := B345_260.box345_260) B345_260.checked,
    Grid.passed_of_check (d := B345_270.box345_270) B345_270.checked,
    Grid.passed_of_check (d := B360_250.box360_250) B360_250.checked,
    Grid.passed_of_check (d := B360_260.box360_260) B360_260.checked,
    Grid.passed_of_check (d := B360_270.box360_270) B360_270.checked,
    Grid.passed_of_check (d := B375_250.box375_250) B375_250.checked,
    Grid.passed_of_check (d := B375_260.box375_260) B375_260.checked,
    Grid.passed_of_check (d := B375_270.box375_270) B375_270.checked,
    Grid.passed_of_check (d := B390_250.box390_250) B390_250.checked,
    Grid.passed_of_check (d := B390_260.box390_260) B390_260.checked,
    Grid.passed_of_check (d := B390_270.box390_270) B390_270.checked,
    Grid.passed_of_check (d := B405_250.box405_250) B405_250.checked,
    Grid.passed_of_check (d := B405_260.box405_260) B405_260.checked,
    Grid.passed_of_check (d := B405_270.box405_270) B405_270.checked,
    Grid.passed_of_check (d := B420_250.box420_250) B420_250.checked,
    Grid.passed_of_check (d := B450_250.box450_250) B450_250.checked,
    Grid.passed_of_check (d := B490_250.box490_250) B490_250.checked,
    Grid.passed_of_check (d := B280_280.box280_280) B280_280.checked,
    Grid.passed_of_check (d := B300_280.box300_280) B300_280.checked,
    Grid.passed_of_check (d := B320_280.box320_280) B320_280.checked,
    Grid.passed_of_check (d := B340_280.box340_280) B340_280.checked,
    Grid.passed_of_check (d := B360_280.box360_280) B360_280.checked,
    Grid.passed_of_check (d := B360_285.box360_285) B360_285.checked,
    Grid.passed_of_check (d := B370_280.box370_280) B370_280.checked,
    Grid.passed_of_check (d := B370_285.box370_285) B370_285.checked,
    Grid.passed_of_check (d := B380_280.box380_280) B380_280.checked,
    Grid.passed_of_check (d := B380_285.box380_285) B380_285.checked,
    Grid.passed_of_check (d := B390_280.box390_280) B390_280.checked,
    Grid.passed_of_check (d := B390_285.box390_285) B390_285.checked,
    Grid.passed_of_check (d := B400_280.box400_280) B400_280.checked,
    Grid.passed_of_check (d := B420_280.box420_280) B420_280.checked,
    Grid.passed_of_check (d := B440_280.box440_280) B440_280.checked,
    Grid.passed_of_check (d := B460_280.box460_280) B460_280.checked,
    Grid.passed_of_check (d := B480_280.box480_280) B480_280.checked,
    Grid.passed_of_check (d := B500_280.box500_280) B500_280.checked,
    Grid.passed_of_check (d := B520_280.box520_280) B520_280.checked,
    Grid.passed_of_check (d := B290_290.box290_290) B290_290.checked,
    Grid.passed_of_check (d := B310_290.box310_290) B310_290.checked,
    Grid.passed_of_check (d := B330_290.box330_290) B330_290.checked,
    Grid.passed_of_check (d := B350_290.box350_290) B350_290.checked,
    Grid.passed_of_check (d := B370_290.box370_290) B370_290.checked,
    Grid.passed_of_check (d := B390_290.box390_290) B390_290.checked,
    Grid.passed_of_check (d := B390_295.box390_295) B390_295.checked,
    Grid.passed_of_check (d := B400_290.box400_290) B400_290.checked,
    Grid.passed_of_check (d := B400_295.box400_295) B400_295.checked,
    Grid.passed_of_check (d := B410_290.box410_290) B410_290.checked,
    Grid.passed_of_check (d := B430_290.box430_290) B430_290.checked,
    Grid.passed_of_check (d := B450_290.box450_290) B450_290.checked,
    Grid.passed_of_check (d := B470_290.box470_290) B470_290.checked,
    Grid.passed_of_check (d := B490_290.box490_290) B490_290.checked,
    Grid.passed_of_check (d := B510_290.box510_290) B510_290.checked,
    Grid.passed_of_check (d := B530_290.box530_290) B530_290.checked,
    Grid.passed_of_check (d := B300_300.box300_300) B300_300.checked,
    Grid.passed_of_check (d := B320_300.box320_300) B320_300.checked,
    Grid.passed_of_check (d := B340_300.box340_300) B340_300.checked,
    Grid.passed_of_check (d := B360_300.box360_300) B360_300.checked,
    Grid.passed_of_check (d := B360_305.box360_305) B360_305.checked,
    Grid.passed_of_check (d := B370_300.box370_300) B370_300.checked,
    Grid.passed_of_check (d := B370_305.box370_305) B370_305.checked,
    Grid.passed_of_check (d := B380_300.box380_300) B380_300.checked,
    Grid.passed_of_check (d := B380_305.box380_305) B380_305.checked,
    Grid.passed_of_check (d := B390_300.box390_300) B390_300.checked,
    Grid.passed_of_check (d := B390_305.box390_305) B390_305.checked,
    Grid.passed_of_check (d := B400_300.box400_300) B400_300.checked,
    Grid.passed_of_check (d := B420_300.box420_300) B420_300.checked,
    Grid.passed_of_check (d := B440_300.box440_300) B440_300.checked,
    Grid.passed_of_check (d := B460_300.box460_300) B460_300.checked,
    Grid.passed_of_check (d := B480_300.box480_300) B480_300.checked,
    Grid.passed_of_check (d := B500_300.box500_300) B500_300.checked,
    Grid.passed_of_check (d := B520_300.box520_300) B520_300.checked,
    Grid.passed_of_check (d := B540_300.box540_300) B540_300.checked,
    Grid.passed_of_check (d := B310_310.box310_310) B310_310.checked,
    Grid.passed_of_check (d := B330_310.box330_310) B330_310.checked,
    Grid.passed_of_check (d := B350_310.box350_310) B350_310.checked,
    Grid.passed_of_check (d := B370_310.box370_310) B370_310.checked,
    Grid.passed_of_check (d := B390_310.box390_310) B390_310.checked,
    Grid.passed_of_check (d := B390_315.box390_315) B390_315.checked,
    Grid.passed_of_check (d := B400_310.box400_310) B400_310.checked,
    Grid.passed_of_check (d := B400_315.box400_315) B400_315.checked,
    Grid.passed_of_check (d := B410_310.box410_310) B410_310.checked,
    Grid.passed_of_check (d := B410_315.box410_315) B410_315.checked,
    Grid.passed_of_check (d := B420_310.box420_310) B420_310.checked,
    Grid.passed_of_check (d := B420_315.box420_315) B420_315.checked,
    Grid.passed_of_check (d := B430_310.box430_310) B430_310.checked,
    Grid.passed_of_check (d := B430_315.box430_315) B430_315.checked,
    Grid.passed_of_check (d := B440_310.box440_310) B440_310.checked,
    Grid.passed_of_check (d := B440_315.box440_315) B440_315.checked,
    Grid.passed_of_check (d := B450_310.box450_310) B450_310.checked,
    Grid.passed_of_check (d := B470_310.box470_310) B470_310.checked,
    Grid.passed_of_check (d := B490_310.box490_310) B490_310.checked,
    Grid.passed_of_check (d := B510_310.box510_310) B510_310.checked,
    Grid.passed_of_check (d := B530_310.box530_310) B530_310.checked,
    Grid.passed_of_check (d := B320_320.box320_320) B320_320.checked,
    Grid.passed_of_check (d := B340_320.box340_320) B340_320.checked,
    Grid.passed_of_check (d := B360_320.box360_320) B360_320.checked,
    Grid.passed_of_check (d := B380_320.box380_320) B380_320.checked,
    Grid.passed_of_check (d := B400_320.box400_320) B400_320.checked,
    Grid.passed_of_check (d := B420_320.box420_320) B420_320.checked,
    Grid.passed_of_check (d := B420_325.box420_325) B420_325.checked,
    Grid.passed_of_check (d := B430_320.box430_320) B430_320.checked,
    Grid.passed_of_check (d := B430_325.box430_325) B430_325.checked,
    Grid.passed_of_check (d := B440_320.box440_320) B440_320.checked,
    Grid.passed_of_check (d := B440_325.box440_325) B440_325.checked,
    Grid.passed_of_check (d := B450_320.box450_320) B450_320.checked,
    Grid.passed_of_check (d := B450_325.box450_325) B450_325.checked,
    Grid.passed_of_check (d := B460_320.box460_320) B460_320.checked,
    Grid.passed_of_check (d := B480_320.box480_320) B480_320.checked,
    Grid.passed_of_check (d := B500_320.box500_320) B500_320.checked,
    Grid.passed_of_check (d := B520_320.box520_320) B520_320.checked,
    Grid.passed_of_check (d := B540_320.box540_320) B540_320.checked,
    True.intro⟩
end Halfspace.Two.Sel.Middle
